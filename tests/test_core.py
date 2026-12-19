import base64
import os
import sys
import tempfile
import unittest
from datetime import datetime, timedelta
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import tickethunter as th  # noqa: E402


def make_train(code: str, start: str = "08:00", arrive: str = "10:00", duration: str = "02:00",
               seats=None, prices=None) -> th.Train:
    return th.Train(
        train_no="1", code=code, from_station="北京", to_station="上海",
        start_time=start, arrive_time=arrive, duration=duration, can_web_buy="Y",
        seats=seats or {"二等座": "有"}, secret_str="x",
        location_code="Q6", from_station_no="01", to_station_no="02", seat_types="O",
        from_telecode="BJP", to_telecode="SHH", start_date="20261218",
        query_date="2026-12-18", prices=prices or {"二等座": 100},
    )


def make_leg(leg_type: str, code: str, dep: datetime, arr: datetime, price: float) -> dict:
    return {
        "leg_type": leg_type, "code": code, "from": "A", "to": "B",
        "dep": dep, "arr": arr, "price": float(price),
        "seat": "经济舱" if leg_type == "flight" else "二等座",
        "date": dep.strftime("%Y-%m-%d"),
    }


class CoreTests(unittest.TestCase):
    def test_train_kind_ok(self):
        self.assertTrue(th.train_kind_ok("G1", "高铁/动车"))
        self.assertTrue(th.train_kind_ok("D2", "高铁/动车"))
        self.assertTrue(th.train_kind_ok("C3", "高铁/动车"))
        self.assertFalse(th.train_kind_ok("K4", "高铁/动车"))
        self.assertTrue(th.train_kind_ok("K4", "普通列车"))
        self.assertFalse(th.train_kind_ok("G1", "普通列车"))
        self.assertTrue(th.train_kind_ok("K4", "全部"))

    def test_presale_sale_time_and_advance(self):
        info = th.train_presale_info(
            "2026-12-31", now=datetime(2026, 12, 17, 7, 59, 45),
            sale_time="08:00", advance_seconds=10,
        )
        self.assertFalse(info["on_sale"])
        self.assertAlmostEqual(info["seconds_until_ready"], 5.0)
        self.assertEqual(info["sale_datetime"], datetime(2026, 12, 17, 8, 0))
        info2 = th.train_presale_info(
            "2026-12-31", now=datetime(2026, 12, 17, 7, 59, 55),
            sale_time="08:00", advance_seconds=10,
        )
        self.assertTrue(info2["on_sale"])

    def test_presale_offset_and_no_sale_time(self):
        info = th.train_presale_info(
            "2026-12-31", now=datetime(2026, 12, 17, 7, 59, 45),
            sale_time="08:00", advance_seconds=10, offset_seconds=60,
        )
        self.assertTrue(info["on_sale"])
        no_time = th.train_presale_info(
            "2026-12-17", now=datetime(2026, 12, 17, 0, 0, 0),
            sale_time="", advance_seconds=5,
        )
        self.assertTrue(no_time["on_sale"])
        self.assertEqual(no_time["ready_datetime"].hour, 0)

    def test_passenger_strings_and_preferences(self):
        passengers = [
            {
                "passenger_name": "张三", "passenger_id_type_code": "1",
                "passenger_id_no": "ID1", "passenger_type": "1",
                "ticket_type": "1", "mobile": "13800000000",
            },
            {
                "passenger_name": "李四", "passenger_id_type_code": "1",
                "passenger_id_no": "ID2", "passenger_type": "3",
                "ticket_type": "3", "mobile": "",
            },
        ]
        ticket_str, old_str = th.build_passenger_strings(passengers, "O")
        self.assertEqual(
            ticket_str,
            "O,0,1,张三,1,ID1,13800000000,N_O,0,3,李四,1,ID2,,N",
        )
        self.assertEqual(old_str, "张三,1,ID1,1_李四,1,ID2,3_")

        capabilities = {
            "can_choose_seats": True, "allowed_seat_types": "O",
            "can_choose_beds": True, "can_choose_mid": True,
        }
        fields, warnings = th.build_order_preference_fields(
            {"seat_positions": ["1A", "1F"], "quiet_carriage": True},
            "O", 2, capabilities, quiet_carriage_available=True,
        )
        self.assertEqual(fields["choose_seats"], "1A1F")
        self.assertEqual(fields["choose_Seats"], "1A1F")
        self.assertEqual(fields["is_jy"], "Y")
        self.assertFalse(warnings)

        fields, warnings = th.build_order_preference_fields(
            {"berth": {"lower": 1, "middle": 1, "upper": 1}},
            "3", 3, capabilities, quiet_carriage_available=False,
        )
        self.assertEqual(fields["seatDetailType"], "111")
        self.assertFalse(warnings)

        capabilities_no_mid = dict(capabilities, can_choose_mid=False)
        fields, warnings = th.build_order_preference_fields(
            {"berth": {"lower": 1, "middle": 1, "upper": 1}},
            "3", 3, capabilities_no_mid, quiet_carriage_available=False,
        )
        self.assertEqual(fields["seatDetailType"], "000")
        self.assertTrue(any("中铺" in w for w in warnings))

        fields, warnings = th.build_order_preference_fields(
            {"seat_positions": ["2A"]}, "O", 1, capabilities,
            quiet_carriage_available=True,
        )
        self.assertEqual(fields["choose_seats"], "")
        self.assertTrue(any("单人" in w for w in warnings))

        fields, warnings = th.build_order_preference_fields(
            {"seat_positions": ["1A", "1F"], "quiet_carriage": True},
            "O", 2, capabilities, quiet_carriage_available=False,
        )
        self.assertEqual(fields["choose_seats"], "1A1F")
        self.assertEqual(fields["is_jy"], "N")
        self.assertTrue(any("静音" in w for w in warnings))
        self.assertTrue(th.quiet_carriage_available("var is_jy = 'Y';"))
        self.assertFalse(th.quiet_carriage_available("var is_jy = 'N';"))

    def test_presale_plan_scheduling(self):
        def make_plan(now, **kwargs):
            params = {
                "sale_time": "08:00", "advance_seconds": 5,
                "base_interval": 30, "sale_burst": True, "now": now,
            }
            params.update(kwargs)
            return th.train_presale_plan("2026-12-31", **params)

        waiting = make_plan(datetime(2026, 12, 17, 7, 50, 0))
        self.assertFalse(waiting["query"])
        self.assertEqual(waiting["phase"], "waiting")
        self.assertAlmostEqual(waiting["next_delay"], 595.0, places=1)

        prewarm = make_plan(datetime(2026, 12, 17, 7, 59, 56))
        self.assertTrue(prewarm["query"])
        self.assertEqual(prewarm["phase"], "prewarm")
        self.assertAlmostEqual(prewarm["next_delay"], 4.0, places=1)

        early = make_plan(datetime(2026, 12, 17, 8, 0, 7))
        self.assertEqual(early["phase"], "burst")
        self.assertAlmostEqual(early["next_delay"], 0.5, places=1)

        mid = make_plan(datetime(2026, 12, 17, 8, 0, 20))
        self.assertEqual(mid["phase"], "burst")
        self.assertAlmostEqual(mid["next_delay"], 1.0, places=1)

        burst = make_plan(datetime(2026, 12, 17, 8, 0, 30))
        self.assertTrue(burst["query"])
        self.assertEqual(burst["phase"], "burst")
        self.assertAlmostEqual(burst["next_delay"], 2.0, places=1)

        long_burst = make_plan(datetime(2026, 12, 17, 8, 2, 1))
        self.assertEqual(long_burst["phase"], "burst")
        self.assertAlmostEqual(long_burst["next_delay"], 5.0, places=1)

        normal = make_plan(datetime(2026, 12, 17, 8, 6, 1))
        self.assertEqual(normal["phase"], "normal")
        self.assertAlmostEqual(normal["next_delay"], 30.0, places=1)

        low_base = make_plan(datetime(2026, 12, 17, 8, 0, 7), base_interval=1)
        self.assertEqual(low_base["base_interval"], 2)
        self.assertAlmostEqual(low_base["next_delay"], 0.5, places=1)

        no_burst = make_plan(datetime(2026, 12, 17, 8, 0, 30), sale_burst=False)
        self.assertEqual(no_burst["phase"], "normal")
        self.assertAlmostEqual(no_burst["next_delay"], 30.0, places=1)

        self.assertAlmostEqual(th.presale_wait_delay(1000), 820.2, places=1)
        self.assertAlmostEqual(th.presale_wait_delay(300), 120.2, places=1)
        self.assertAlmostEqual(th.presale_wait_delay(100), 40.2, places=1)
        self.assertAlmostEqual(th.presale_wait_delay(30), 30.0, places=1)

    def test_rail_combined(self):
        first = [make_train("G1", "08:00", "10:00", "02:00")]
        second = [make_train("G2", "14:00", "16:00", "02:00")]
        combos = th.find_rail_combined_trips(
            first, second, ["二等座"], ticket_type="成人票",
            min_transfer=60, max_transfer=600,
        )
        self.assertEqual(len(combos), 1)
        combo = combos[0]
        self.assertEqual(combo["mode"], "rail_rail")
        self.assertEqual(combo["seat1"], "二等座")
        self.assertEqual(combo["wait_min"], 240.0)

    def test_air_rail_combined(self):
        flights = [{
            "flight_no": "MU1", "airline": "东航", "from": "北京", "to": "上海",
            "departure": "2026-12-18 08:00:00", "arrival": "2026-12-18 10:00:00",
            "price": 500, "transfers": 0,
        }]
        trains = [make_train("G2", "14:00", "16:00", "02:00")]
        combos = th.find_combined_trips(
            flights, trains, "2026-12-18", ["二等座"], min_transfer=60, max_transfer=600,
        )
        self.assertEqual(len(combos), 1)
        self.assertEqual(combos[0]["mode"], "air_rail")
        self.assertEqual(combos[0]["seat1"], "")
        self.assertEqual(combos[0]["seat"], "二等座")

    def test_multi_leg_modes(self):
        self.assertEqual(len(th.MULTI_LEG_MODES), 14)
        self.assertEqual(sum(1 for m in th.MULTI_LEG_MODES if len(m) == 1), 2)
        self.assertEqual(sum(1 for m in th.MULTI_LEG_MODES if len(m) == 2), 4)
        self.assertEqual(sum(1 for m in th.MULTI_LEG_MODES if len(m) == 3), 8)

    def test_multi_leg_two_and_three(self):
        base = datetime(2026, 12, 18, 8, 0)
        l1 = [
            make_leg("flight", "F1", base, base + timedelta(hours=2), 500),
            make_leg("flight", "F2", base + timedelta(hours=1), base + timedelta(hours=3), 300),
        ]
        l2 = [
            make_leg("train", "G1", base + timedelta(hours=4), base + timedelta(hours=6), 100),
            make_leg("train", "G2", base + timedelta(hours=7), base + timedelta(hours=8), 80),
        ]
        l3 = [
            make_leg("flight", "F3", base + timedelta(hours=12), base + timedelta(hours=14), 400),
            make_leg("flight", "F4", base + timedelta(hours=10), base + timedelta(hours=11), 350),
        ]
        two = th.find_multi_leg_trips(
            [l1, l2], min_transfer=60, max_transfer=600, same_day_only=True,
            mode="飞铁", limit=20,
        )
        self.assertEqual(len(two), 4)
        self.assertTrue(all(r["leg_count"] == 2 for r in two))
        three = th.find_multi_leg_trips(
            [l1, l2, l3], min_transfer=60, max_transfer=600, same_day_only=True,
            mode="飞铁飞", limit=20,
        )
        self.assertEqual(len(three), 8)
        self.assertTrue(all(len(r["legs"]) == 3 for r in three))

    def test_leg_builders(self):
        flights = [
            {"price": 500, "transfers": 0, "departure": "2026-12-18 08:00:00",
             "arrival": "2026-12-18 10:00:00", "flight_no": "F1", "from": "A", "to": "B"},
            {"price": 300, "transfers": 1, "departure": "2026-12-18 11:00:00",
             "arrival": "2026-12-18 14:00:00", "flight_no": "F2", "from": "A", "to": "B"},
        ]
        self.assertEqual(len(th.build_flight_leg_options(flights, "bjs", "sha", "2026-12-18")), 2)
        self.assertEqual(
            len(th.build_flight_leg_options(flights, "bjs", "sha", "2026-12-18", direct_only=True)), 1
        )
        g = make_train("G1")
        k = make_train("K1")
        self.assertEqual(
            [leg["code"] for leg in th.build_train_leg_options([g, k], ["二等座"])], ["G1", "K1"]
        )
        self.assertEqual(
            [leg["code"] for leg in th.build_train_leg_options(
                [g, k], ["二等座"], high_speed_only=True
            )],
            ["G1"],
        )

    def test_non_json_login_response_gets_friendly_error(self):
        class FakeResponse:
            status_code = 200
            headers = {"content-type": "text/html; charset=utf-8"}

            def json(self):
                raise ValueError("Expecting value: line 1 column 1 (char 0)")

        client = th.Train12306()
        with self.assertRaises(RuntimeError) as ctx:
            client._response_json(FakeResponse(), "获取登录二维码")
        message = str(ctx.exception)
        self.assertIn("非 JSON", message)
        self.assertNotIn("Expecting value", message)

    def test_qr_login_retries_html_and_auto_refreshes(self):
        class Resp:
            status_code = 200
            headers = {"content-type": "application/json"}

            def __init__(self, data=None, text=""):
                self._data = data
                self.text = text

            def json(self):
                if self._data is None:
                    raise ValueError("Expecting value: line 1 column 1 (char 0)")
                return self._data

        class FakeSession:
            def __init__(self):
                self.qr_created = 0
                self.checks = 0

            def get(self, url, **kwargs):
                if url.endswith("/otn/resources/login.html"):
                    return Resp(text="<html>")
                if url.endswith("/passport/web/checkqr"):
                    self.checks += 1
                    if self.checks == 1:
                        return Resp(text="<html>")  # 模拟风控返回网页
                    if self.checks == 2:
                        return Resp({"result_code": "3"})  # 二维码过期
                    return Resp({"result_code": "2"})  # 已确认
                if url.endswith("/otn/index/initMy12306"):
                    return Resp(text="ok")
                if url.endswith("/otn/login/checkUser"):
                    return Resp({"data": {"flag": True}})
                return Resp(text="")

            def post(self, url, **kwargs):
                if url.endswith("/passport/web/create-qr64"):
                    self.qr_created += 1
                    image = base64.b64encode(f"qr{self.qr_created}".encode()).decode()
                    return Resp({
                        "result_code": "0", "uuid": f"u{self.qr_created}", "image": image,
                    })
                if url.endswith("/passport/web/auth/uamtk"):
                    return Resp({"newapptk": "tk"})
                if url.endswith("/otn/uamauthclient"):
                    return Resp(text="ok")
                if url.endswith("/otn/login/checkUser"):
                    return Resp({"data": {"flag": True}})
                return Resp(text="")

        client = th.Train12306()
        fake = FakeSession()
        client.s = fake
        with tempfile.TemporaryDirectory() as td:
            qr_path = os.path.join(td, "qr.png")
            with mock.patch("tickethunter.time.sleep", lambda *a, **k: None):
                client.login_by_qr(qr_path=qr_path, timeout=5)
            self.assertTrue(client.logged_in)
            self.assertEqual(fake.qr_created, 2)  # 首次 + 过期自动刷新
            self.assertEqual(fake.checks, 3)
            self.assertTrue(os.path.exists(qr_path))

    def test_waitlist_status_detection(self):
        self.assertTrue(th.is_waitlist_status("候补"))
        self.assertTrue(th.is_waitlist_status("可候补"))
        self.assertFalse(th.is_waitlist_status("有"))
        self.assertFalse(th.is_waitlist_status("12"))
        self.assertFalse(th.is_waitlist_status(""))

    def test_smart_train_dates(self):
        from datetime import date as _date
        base = "2026-12-20"
        today = _date(2026, 12, 19)
        self.assertEqual(
            th.smart_train_dates(base, "after2", today),
            ["2026-12-20", "2026-12-21", "2026-12-22"],
        )
        self.assertEqual(
            th.smart_train_dates(base, "around1", today),
            ["2026-12-20", "2026-12-21", "2026-12-19"],
        )
        # 过去日期被排除
        self.assertEqual(
            th.smart_train_dates("2026-12-19", "around1", today),
            ["2026-12-19", "2026-12-20"],
        )

    def test_infer_station_sale_time(self):
        class FakeTrain:
            def __init__(self, sale_time):
                self.sale_time = sale_time

        trains = [
            FakeTrain("202612111545"),
            FakeTrain("202612111545"),
            FakeTrain("202612111600"),
            FakeTrain(""),
        ]
        self.assertEqual(th.infer_station_sale_hhmm(trains), "15:45")
        self.assertEqual(th.infer_station_sale_hhmm([FakeTrain("bad")]), "")
        self.assertEqual(th.sale_time_hhmm("202612241545"), "15:45")
        self.assertEqual(th.sale_time_hhmm("bad"), "")
        self.assertEqual(
            th.train_presale_info("2027-01-07", now=datetime(2026, 12, 19, 20, 0),
                                   sale_time="1545")["sale_datetime"],
            th.train_presale_info("2027-01-07", now=datetime(2026, 12, 19, 20, 0),
                                   sale_time="15:45")["sale_datetime"],
        )

    def test_route_train_presale_blockers(self):
        blockers = th.route_train_presale_blockers(
            ["flight", "train"], ["2026-12-20", "2027-01-07"],
            now=datetime(2026, 12, 19, 20, 0, 0),
        )
        self.assertEqual(len(blockers), 1)
        self.assertEqual(blockers[0]["leg"], 2)
        self.assertEqual(blockers[0]["date"], "2027-01-07")
        self.assertEqual(blockers[0]["sale_date"], "2026-12-24")
        # A date within the 15-day presale window is not blocked.
        self.assertFalse(th.route_train_presale_blockers(
            ["train"], ["2026-12-25"], now=datetime(2026, 12, 19, 20, 0, 0),
        ))

    def test_dynamic_clock_from_response_headers(self):
        from datetime import timezone
        from email.utils import format_datetime

        class Resp:
            def __init__(self, date_header):
                self.headers = {"Date": date_header}

        server = datetime(2026, 1, 1, 0, 0, 0, tzinfo=timezone.utc)
        header = format_datetime(server, usegmt=True)
        client = th.Train12306(stations_file="stations.json")
        t0 = server.timestamp() - 20.0
        client._update_clock_from_response(Resp(header), t0, t0 + 0.2)
        self.assertAlmostEqual(client.clock_offset, 19.9, places=2)
        self.assertAlmostEqual(client.clock_rtt, 0.2, places=2)
        # A much slower response must not move the clock estimate.
        before = client.clock_offset
        client._update_clock_from_response(Resp(header), t0, t0 + 2.0)
        self.assertEqual(client.clock_offset, before)

    def test_query_cache_client(self):
        class FakeClient:
            def __init__(self):
                self.calls = []

            def query(self, date, from_code, to_code, purpose_codes="ADULT"):
                self.calls.append((date, from_code, to_code, purpose_codes))
                return [{"date": date, "purpose": purpose_codes}]

        real = FakeClient()
        cached = th.QueryCacheClient(real, ttl=0.35)
        a = cached.query("2026-12-18", "BJP", "SHH")
        b = cached.query("2026-12-18", "BJP", "SHH")
        self.assertIs(a, b)
        self.assertEqual(len(real.calls), 1)
        cached.query("2026-12-18", "BJP", "SHH", "0X00")
        self.assertEqual(len(real.calls), 2)
        cached.query("2026-12-18", "BJP", "SHH", "0X00")
        self.assertEqual(len(real.calls), 2)

    def test_auto_book_fallback_only_before_queue(self):
        class FakeTrainClient:
            def __init__(self, trains):
                self.trains = trains

            def station_code(self, name):
                return name

            def query(self, date, from_code, to_code, purpose_codes="ADULT"):
                return self.trains

        class FakeNotifier:
            def __init__(self):
                self.sent = []

            def send(self, title, body):
                self.sent.append((title, body))

        trains = [
            make_train("G1", "08:00", "10:00"),
            make_train("G2", "09:00", "11:00"),
            make_train("G3", "10:00", "12:00"),
        ]

        class EarlyFailBook:
            def __init__(self):
                self.calls = []
                self._book_stage = ""

            def book(self, date, train, seat, **kwargs):
                self.calls.append(train.code)
                if len(self.calls) == 1:
                    self._book_stage = "submitOrderRequest"
                    raise RuntimeError("提交订单请求失败")
                self._book_stage = "done"
                return "ORDER123"

        class QueueFailBook:
            def __init__(self):
                self.calls = []
                self._book_stage = ""

            def book(self, date, train, seat, **kwargs):
                self.calls.append(train.code)
                self._book_stage = "confirmSingleForQueue"
                raise RuntimeError("confirmSingleForQueue 失败")

        with tempfile.TemporaryDirectory() as tmp:
            task = {
                "name": "fallback", "date": "2026-12-18", "from": "北京", "to": "上海",
                "seats": ["二等座"], "auto_book": True, "book_max_attempts": 3,
            }
            state = th.State(Path(tmp) / "state.json")
            client = FakeTrainClient(trains)
            notifier = FakeNotifier()
            book = EarlyFailBook()
            hit = th.handle_train_task(
                task, client, notifier, state, book_client=book, clock_offset=0.0
            )
            self.assertTrue(hit)
            self.assertEqual(book.calls, ["G1", "G2"])
            self.assertTrue(state.is_booked("fallback"))
            self.assertEqual(len(notifier.sent), 1)

            state2 = th.State(Path(tmp) / "state2.json")
            task2 = dict(task, name="queue_fail")
            notifier2 = FakeNotifier()
            book2 = QueueFailBook()
            th.handle_train_task(
                task2, client, notifier2, state2, book_client=book2, clock_offset=0.0
            )
            self.assertEqual(book2.calls, ["G1"])
            self.assertFalse(state2.is_booked("queue_fail"))

    def test_auto_book_multi_passenger_wiring(self):
        class FakeTrainClient:
            def station_code(self, name):
                return name

            def query(self, date, from_code, to_code, purpose_codes="ADULT"):
                return [make_train("G1", "08:00", "10:00")]

        class FakeNotifier:
            def send(self, title, body):
                pass

        class CaptureBook:
            def __init__(self):
                self._book_stage = ""
                self.kwargs = {}

            def book(self, date, train, seat, **kwargs):
                self.kwargs = kwargs
                self._book_stage = "done"
                return "ORDER1"

        with tempfile.TemporaryDirectory() as tmp:
            task = {
                "name": "multi", "date": "2026-12-18", "from": "北京", "to": "上海",
                "seats": ["二等座"], "auto_book": True,
                "passengers": [
                    {"passenger_name": "张三", "passenger_id_no": "ID1",
                     "passenger_type": "1", "ticket_type": "1"},
                    {"passenger_name": "李四", "passenger_id_no": "ID2",
                     "passenger_type": "3", "ticket_type": "3"},
                ],
                "seat_positions": ["1A", "1F"],
                "berth_pref": {"lower": 0, "middle": 0, "upper": 0},
                "quiet_carriage": True,
            }
            state = th.State(Path(tmp) / "state.json")
            book = CaptureBook()
            hit = th.handle_train_task(
                task, FakeTrainClient(), FakeNotifier(), state,
                book_client=book, clock_offset=0.0,
            )
            self.assertTrue(hit)
            self.assertEqual(len(book.kwargs["passengers"]), 2)
            self.assertEqual(book.kwargs["preferences"]["seat_positions"], ["1A", "1F"])
            self.assertTrue(book.kwargs["preferences"]["quiet_carriage"])
            self.assertTrue(state.is_booked("multi"))

    def test_book_multi_passenger_payloads(self):
        class FakeResponse:
            def __init__(self, text="", payload=None):
                self.text = text
                self.payload = payload

            def json(self):
                return self.payload

        html = (
            "globalRepeatSubmitToken = 'TOKEN';\n"
            "var ticketInfoForPassengerForm = "
            '{"key_check_isChange":"KEY","leftTicketStr":"LEFT","train_location":"LOC",'
            '"queryLeftTicketRequestDTO":{"train_date":"2026-12-18","train_no":"1",'
            '"station_train_code":"G1","from_station":"BJP","to_station":"SHH"}};\n'
            "var is_jy = 'Y';\n"
        )
        calls = []
        client = th.Train12306(stations_file="stations.json")
        train = make_train("G1")

        def fake_post(path, data, referer=None):
            calls.append((path, dict(data)))
            if "submitOrderRequest" in path:
                return {"status": True, "data": "OK"}
            if "checkOrderInfo" in path:
                return {"status": True, "data": {
                    "submitStatus": True, "ifShowPassCode": "N",
                    "canChooseSeats": "Y", "choose_Seats": "O",
                    "canChooseBeds": "N", "isCanChooseMid": "N",
                }}
            if "getQueueCount" in path:
                return {"status": True, "data": {"countT": "1", "count": "1", "ticket": "0"}}
            if "confirmSingleForQueue" in path:
                return {"status": True, "data": {"submitStatus": True}}
            if "resultOrderForDcQueue" in path:
                return {"status": True}
            raise AssertionError(f"unexpected post: {path}")

        def fake_get(url, **kwargs):
            if "initDc" in url:
                return FakeResponse(text=html)
            if "queryOrderWaitTime" in url:
                return FakeResponse(payload={"status": True, "data": {"orderId": "ORDER1"}})
            raise AssertionError(f"unexpected get: {url}")

        client._post_json = fake_post
        client.s.get = fake_get
        passengers = [
            {"passenger_name": "张三", "passenger_id_no": "ID1",
             "passenger_id_type_code": "1", "passenger_type": "1", "ticket_type": "1"},
            {"passenger_name": "李四", "passenger_id_no": "ID2",
             "passenger_id_type_code": "1", "passenger_type": "3", "ticket_type": "3"},
        ]
        order = client.book(
            "2026-12-18", train, "二等座",
            passengers=passengers,
            preferences={"seat_positions": ["1A", "1F"], "quiet_carriage": True},
        )
        self.assertEqual(order, "ORDER1")
        confirm = next(data for path, data in calls if "confirmSingleForQueue" in path)
        self.assertEqual(
            confirm["passengerTicketStr"],
            "O,0,1,张三,1,ID1,,N_O,0,3,李四,1,ID2,,N",
        )
        self.assertEqual(confirm["oldPassengerStr"], "张三,1,ID1,1_李四,1,ID2,3_")
        self.assertEqual(confirm["choose_seats"], "1A1F")
        self.assertEqual(confirm["choose_Seats"], "1A1F")
        self.assertEqual(confirm["is_jy"], "Y")
        self.assertEqual(confirm["purpose_codes"], "00")
        self.assertEqual(confirm["whatsSelect"], "1")
        submit = next(data for path, data in calls if "submitOrderRequest" in path)
        self.assertEqual(submit["purpose_codes"], "ADULT")
        self.assertEqual(client._book_stage, "done")

    def test_order_uncertain_blocks_retry(self):
        class FakeTrainClient:
            def station_code(self, name):
                return name

            def query(self, date, from_code, to_code, purpose_codes="ADULT"):
                return [make_train("G1", "08:00", "10:00")]

        class FakeNotifier:
            def __init__(self):
                self.sent = []

            def send(self, title, body):
                self.sent.append((title, body))

        class QueueFailBook:
            def __init__(self):
                self._book_stage = ""
                self.calls = 0

            def book(self, *args, **kwargs):
                self.calls += 1
                self._book_stage = "confirmSingleForQueue"
                raise RuntimeError("网络中断，订单结果不明")

        with tempfile.TemporaryDirectory() as tmp:
            state = th.State(Path(tmp) / "state.json")
            notifier = FakeNotifier()
            book = QueueFailBook()
            task = {
                "name": "uncertain", "date": "2026-12-18", "from": "北京", "to": "上海",
                "seats": ["二等座"], "auto_book": True,
            }
            hit = th.handle_train_task(
                task, FakeTrainClient(), notifier, state,
                book_client=book, clock_offset=0.0,
            )
            self.assertTrue(hit)
            self.assertTrue(state.is_uncertain("uncertain"))
            self.assertTrue(notifier.sent and "订单待核对" in notifier.sent[0][0])
            # A second call must stop before querying/booking again.
            hit2 = th.handle_train_task(
                task, FakeTrainClient(), notifier, state,
                book_client=book, clock_offset=0.0,
            )
            self.assertFalse(hit2)
            self.assertEqual(book.calls, 1)
            state.clear_uncertain("uncertain")
            self.assertFalse(th.State(Path(tmp) / "state.json").is_uncertain("uncertain"))

    def test_state_booked(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "state.json"
            state = th.State(path)
            self.assertFalse(state.is_booked("task"))
            state.mark_booked("task", "E123")
            self.assertTrue(state.is_booked("task"))
            state.mark_uncertain("other", "detail")
            self.assertTrue(state.is_uncertain("other"))
            state.mark_booked("other", "E124")
            self.assertFalse(state.is_uncertain("other"))
            reloaded = th.State(path)
            self.assertTrue(reloaded.is_booked("task"))
            self.assertEqual(reloaded.get_booked_order_id("task"), "E123")
            self.assertTrue(reloaded.is_booked("other"))


if __name__ == "__main__":
    unittest.main()
