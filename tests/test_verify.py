import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))
import verify_zero_float as vzf


def test_cycle12_zero_float_verifier():
    payload = vzf.main()
    assert payload["certificates"]["ast_audit"] == "ZERO_FLOAT_AST_CLEAN"
    cert_path = ROOT / "verify" / "c12_exact_certificate.json"
    disk = json.loads(cert_path.read_text(encoding="utf-8"))
    assert disk["master_sha256"] == payload["master_sha256"]
