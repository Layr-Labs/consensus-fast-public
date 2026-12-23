import ConsensusCandidate.Specs.StrictBase

namespace Das.Strict

theorem rest_ok_0_3 : checkPairs regBlk0 regBlk3 = true := by decide
theorem rest_ok_0_5 : checkPairs regBlk0 aug2Blk0 = true := by decide
theorem rest_ok_0_6 : checkPairs regBlk0 aug2Blk1 = true := by decide
theorem rest_ok_0_7 : checkPairs regBlk0 aug3Blk0 = true := by decide
theorem rest_ok_0_9 : checkPairs regBlk0 aug5Blk0 = true := by decide
theorem rest_ok_0_10 : checkPairs regBlk0 aug6Blk0 = true := by decide
theorem rest_ok_1_4 : checkPairs regBlk1 aug1Blk0 = true := by decide
theorem rest_ok_2_2 : checkPairs regBlk2 regBlk2 = true := by decide
theorem rest_ok_2_5 : checkPairs regBlk2 aug2Blk0 = true := by decide
theorem rest_ok_3_4 : checkPairs regBlk3 aug1Blk0 = true := by decide
theorem rest_ok_3_6 : checkPairs regBlk3 aug2Blk1 = true := by decide
theorem rest_ok_3_9 : checkPairs regBlk3 aug5Blk0 = true := by decide
theorem rest_ok_3_10 : checkPairs regBlk3 aug6Blk0 = true := by decide
theorem rest_ok_5_7 : checkPairs aug2Blk0 aug3Blk0 = true := by decide
theorem rest_ok_5_8 : checkPairs aug2Blk0 aug4Blk0 = true := by decide
theorem rest_ok_7_8 : checkPairs aug3Blk0 aug4Blk0 = true := by decide

end Das.Strict
