import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_0 : checkPairs regBlk0 regBlk0 = true := by decide
theorem rest_ok_0_4 : checkPairs regBlk0 aug1Blk0 = true := by decide
theorem rest_ok_0_8 : checkPairs regBlk0 aug4Blk0 = true := by decide
theorem rest_ok_1_1 : checkPairs regBlk1 regBlk1 = true := by decide
theorem rest_ok_1_7 : checkPairs regBlk1 aug3Blk0 = true := by decide
theorem rest_ok_2_3 : checkPairs regBlk2 regBlk3 = true := by decide
theorem rest_ok_2_4 : checkPairs regBlk2 aug1Blk0 = true := by decide
theorem rest_ok_2_8 : checkPairs regBlk2 aug4Blk0 = true := by decide
theorem rest_ok_2_10 : checkPairs regBlk2 aug6Blk0 = true := by decide
theorem rest_ok_5_6 : checkPairs aug2Blk0 aug2Blk1 = true := by decide
theorem rest_ok_6_6 : checkPairs aug2Blk1 aug2Blk1 = true := by decide
theorem rest_ok_6_9 : checkPairs aug2Blk1 aug5Blk0 = true := by decide
theorem rest_ok_7_7 : checkPairs aug3Blk0 aug3Blk0 = true := by decide
theorem rest_ok_7_10 : checkPairs aug3Blk0 aug6Blk0 = true := by decide
theorem rest_ok_8_8 : checkPairs aug4Blk0 aug4Blk0 = true := by decide
theorem rest_ok_9_9 : checkPairs aug5Blk0 aug5Blk0 = true := by decide
theorem rest_ok_9_10 : checkPairs aug5Blk0 aug6Blk0 = true := by decide

end Das.Strict
