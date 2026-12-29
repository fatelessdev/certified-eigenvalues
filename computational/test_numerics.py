"""pytest entry points: one test per check in `verify_numerics.py`."""

import json

import pytest
import verify_numerics as vn


@pytest.mark.parametrize("check", vn.CHECKS, ids=lambda c: c.__name__)
def test_check(check):
    ok, detail = check()
    assert ok, detail


def test_proposed_certificate_is_valid(tmp_path):
    """The generator produces a valid certificate for another matrix as well."""
    path = tmp_path / "certificate.json"
    path.write_text(json.dumps(vn.propose_certificate([[2, -1, 0], [-1, 2, -1], [0, -1, 2]])))
    assert all(vn.validity_conditions(vn.load_certificate(path)).values())
