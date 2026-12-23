import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_0 : checkPairs regBlk0 regBlk0 = true := by decide
theorem rest_ok_0_7 : checkPairs regBlk0 aug3Blk0 = true := by decide
theorem rest_ok_0_10 : checkPairs regBlk0 aug5Blk1 = true := by decide
theorem rest_ok_1_1 : checkPairs regBlk1 regBlk1 = true := by decide
theorem rest_ok_1_5 : checkPairs regBlk1 aug2Blk0 = true := by decide
theorem rest_ok_1_8 : checkPairs regBlk1 aug4Blk0 = true := by decide
theorem rest_ok_1_11 : checkPairs regBlk1 aug6Blk0 = true := by decide
theorem rest_ok_2_6 : checkPairs regBlk2 aug2Blk1 = true := by decide
theorem rest_ok_2_7 : checkPairs regBlk2 aug3Blk0 = true := by decide
theorem rest_ok_4_11 : checkPairs aug1Blk0 aug6Blk0 = true := by decide
theorem rest_ok_5_8 : checkPairs aug2Blk0 aug4Blk0 = true := by decide
theorem rest_ok_5_11 : checkPairs aug2Blk0 aug6Blk0 = true := by decide
theorem rest_ok_7_7 : checkPairs aug3Blk0 aug3Blk0 = true := by decide
theorem rest_ok_7_10 : checkPairs aug3Blk0 aug5Blk1 = true := by decide
theorem rest_ok_7_11 : checkPairs aug3Blk0 aug6Blk0 = true := by decide
theorem rest_ok_8_9 : checkPairs aug4Blk0 aug5Blk0 = true := by decide
theorem rest_ok_9_9 : checkPairs aug5Blk0 aug5Blk0 = true := by decide
theorem rest_ok_9_11 : checkPairs aug5Blk0 aug6Blk0 = true := by decide
theorem rest_ok_10_10 : checkPairs aug5Blk1 aug5Blk1 = true := by decide
theorem rest_ok_10_11 : checkPairs aug5Blk1 aug6Blk0 = true := by decide

end Das.Strict
