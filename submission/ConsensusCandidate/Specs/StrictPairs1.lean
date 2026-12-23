import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_3 : checkPairs regBlk0 regBlk3 = true := by decide
theorem rest_ok_0_8 : checkPairs regBlk0 aug4Blk0 = true := by decide
theorem rest_ok_0_9 : checkPairs regBlk0 aug5Blk0 = true := by decide
theorem rest_ok_0_11 : checkPairs regBlk0 aug6Blk0 = true := by decide
theorem rest_ok_1_6 : checkPairs regBlk1 aug2Blk1 = true := by decide
theorem rest_ok_2_2 : checkPairs regBlk2 regBlk2 = true := by decide
theorem rest_ok_2_4 : checkPairs regBlk2 aug1Blk0 = true := by decide
theorem rest_ok_2_9 : checkPairs regBlk2 aug5Blk0 = true := by decide
theorem rest_ok_2_10 : checkPairs regBlk2 aug5Blk1 = true := by decide
theorem rest_ok_3_3 : checkPairs regBlk3 regBlk3 = true := by decide
theorem rest_ok_3_9 : checkPairs regBlk3 aug5Blk0 = true := by decide
theorem rest_ok_3_11 : checkPairs regBlk3 aug6Blk0 = true := by decide
theorem rest_ok_4_9 : checkPairs aug1Blk0 aug5Blk0 = true := by decide
theorem rest_ok_5_9 : checkPairs aug2Blk0 aug5Blk0 = true := by decide
theorem rest_ok_6_6 : checkPairs aug2Blk1 aug2Blk1 = true := by decide
theorem rest_ok_6_8 : checkPairs aug2Blk1 aug4Blk0 = true := by decide
theorem rest_ok_7_8 : checkPairs aug3Blk0 aug4Blk0 = true := by decide
theorem rest_ok_8_11 : checkPairs aug4Blk0 aug6Blk0 = true := by decide
theorem rest_ok_11_11 : checkPairs aug6Blk0 aug6Blk0 = true := by decide

end Das.Strict
