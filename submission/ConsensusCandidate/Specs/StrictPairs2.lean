import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_2 : checkPairs regBlk0 regBlk2 = true := by decide
theorem rest_ok_0_5 : checkPairs regBlk0 aug2Blk0 = true := by decide
theorem rest_ok_1_3 : checkPairs regBlk1 regBlk3 = true := by decide
theorem rest_ok_1_4 : checkPairs regBlk1 aug1Blk0 = true := by decide
theorem rest_ok_2_3 : checkPairs regBlk2 regBlk3 = true := by decide
theorem rest_ok_2_5 : checkPairs regBlk2 aug2Blk0 = true := by decide
theorem rest_ok_2_11 : checkPairs regBlk2 aug6Blk0 = true := by decide
theorem rest_ok_3_5 : checkPairs regBlk3 aug2Blk0 = true := by decide
theorem rest_ok_3_8 : checkPairs regBlk3 aug4Blk0 = true := by decide
theorem rest_ok_3_10 : checkPairs regBlk3 aug5Blk1 = true := by decide
theorem rest_ok_4_4 : checkPairs aug1Blk0 aug1Blk0 = true := by decide
theorem rest_ok_4_5 : checkPairs aug1Blk0 aug2Blk0 = true := by decide
theorem rest_ok_4_6 : checkPairs aug1Blk0 aug2Blk1 = true := by decide
theorem rest_ok_4_8 : checkPairs aug1Blk0 aug4Blk0 = true := by decide
theorem rest_ok_5_5 : checkPairs aug2Blk0 aug2Blk0 = true := by decide
theorem rest_ok_6_7 : checkPairs aug2Blk1 aug3Blk0 = true := by decide
theorem rest_ok_6_9 : checkPairs aug2Blk1 aug5Blk0 = true := by decide
theorem rest_ok_6_10 : checkPairs aug2Blk1 aug5Blk1 = true := by decide
theorem rest_ok_9_10 : checkPairs aug5Blk0 aug5Blk1 = true := by decide

end Das.Strict
