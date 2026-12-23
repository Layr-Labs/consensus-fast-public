import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_1 : checkPairs regBlk0 regBlk1 = true := by decide
theorem rest_ok_1_2 : checkPairs regBlk1 regBlk2 = true := by decide
theorem rest_ok_1_8 : checkPairs regBlk1 aug4Blk0 = true := by decide
theorem rest_ok_1_9 : checkPairs regBlk1 aug5Blk0 = true := by decide
theorem rest_ok_2_6 : checkPairs regBlk2 aug2Blk1 = true := by decide
theorem rest_ok_3_3 : checkPairs regBlk3 regBlk3 = true := by decide
theorem rest_ok_3_7 : checkPairs regBlk3 aug3Blk0 = true := by decide
theorem rest_ok_4_5 : checkPairs aug1Blk0 aug2Blk0 = true := by decide
theorem rest_ok_4_6 : checkPairs aug1Blk0 aug2Blk1 = true := by decide
theorem rest_ok_4_10 : checkPairs aug1Blk0 aug6Blk0 = true := by decide
theorem rest_ok_5_5 : checkPairs aug2Blk0 aug2Blk0 = true := by decide
theorem rest_ok_5_10 : checkPairs aug2Blk0 aug6Blk0 = true := by decide
theorem rest_ok_7_9 : checkPairs aug3Blk0 aug5Blk0 = true := by decide
theorem rest_ok_8_9 : checkPairs aug4Blk0 aug5Blk0 = true := by decide
theorem rest_ok_8_10 : checkPairs aug4Blk0 aug6Blk0 = true := by decide
theorem rest_ok_10_10 : checkPairs aug6Blk0 aug6Blk0 = true := by decide

end Das.Strict
