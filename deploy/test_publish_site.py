import os
import unittest
from unittest.mock import patch

from deploy import publish_site as pub


class WebsitePublisherTests(unittest.TestCase):
    def test_squash_hint_requires_verified_merge_and_ci(self):
        sha = "a" * 40
        pr = dict(merge_commit_sha=sha, merged_at="today",
                  base=dict(ref="main", repo=dict(full_name=pub.REPO)),
                  merged_by=dict(id=pub.OWNER_ID))
        with patch.dict(os.environ, {"GOLDBACH_SITE_CI": "jenkins", "GOLDBACH_SITE_RELEASE_MERGER_IDS": ""}), \
                patch.object(pub, "git", return_value=b"Change (#7440)\n"), \
                patch.object(pub, "jenkins_release") as ci:
            for result in (None, {"conclusion": "success"}):
                ci.return_value = result
                with patch.object(pub, "api", side_effect=[[], pr]) as api:
                    self.assertEqual(pub.verified(sha), result is not None)
                    api.assert_called_with("/pulls/7440")
                    ci.assert_called_with(sha)
            ci.reset_mock()
            for change in (dict(merge_commit_sha="b" * 40), dict(merged_at=None),
                           dict(base=dict(pr["base"], ref="dev")), dict(merged_by=dict(id=0))):
                with self.subTest(change=change), patch.object(pub, "api", side_effect=[[], dict(pr, **change)]):
                    with self.assertRaises(RuntimeError):
                        pub.verified(sha)
            ci.assert_not_called()
