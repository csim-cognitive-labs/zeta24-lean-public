"""pytest : les contrôles de e378_verify.py doivent tous être PASS (lit e378_verification.json)."""
import json, pathlib
HERE=pathlib.Path(__file__).resolve().parent
def test_all_checks_pass():
    v=json.loads((HERE/'e378_verification.json').read_text())
    fails=[c for c in v['checks'] if c['status']!='PASS']
    assert not fails, fails
def test_internal-app_band_covers_truth():
    v=json.loads((HERE/'e378_verification.json').read_text())
    assert v['internal-app_comparison_summary']['truth_in_band_rate']>=0.8
