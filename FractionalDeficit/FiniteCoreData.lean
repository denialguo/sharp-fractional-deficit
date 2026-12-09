import FractionalDeficit.FiniteCoreCoverage

namespace FractionalDeficit.FiniteCore

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def layout4_0 : Layout 4 := ⟨63, [(0, 0), (40210710958665, 12), (80421421917330, 30), (6876031573931739, 63)], [
  (0, []),
  (12, []),
  (18, [(2, 3)]),
  (30, []),
  (33, [(1, 3), (2, 1)]),
  (45, [(1, 2)]),
  (51, [(1, 2), (1, 3)]),
  (63, [])
]⟩

def layout4_1 : Layout 4 := ⟨33, [(0, 0), (36873, 32), (618628645440, 12), (618628682313, 44), (1237257290880, 30), (39592082276352, 1), (39592082313225, 33), (40210710921792, 13), (40210710958665, 45), (3378936977855625, 62), (3418529060095104, 31), (6796228780659849, 63)], [
  (0, []),
  (1, []),
  (12, []),
  (13, []),
  (18, [(2, 3)]),
  (19, [(2, 3)]),
  (30, []),
  (31, []),
  (32, []),
  (33, []),
  (44, []),
  (45, []),
  (50, [(2, 3)]),
  (51, [(2, 3)]),
  (62, []),
  (63, [])
]⟩

def layouts4 : List (Layout 4) := [layout4_0, layout4_1]

def normalizations4 : List (Normalization 4) := [
  (12, 1, [(1, 2), (1, 3)]),
  (18, 1, [(1, 2)]),
  (33, 1, []),
  (63, 0, [])
]

private def partition4_p0_n7 : Cover (PartitionObstruction 4) := .prune (.isolated 0)
private theorem partition4_p0_n7_ok :
    partition4_p0_n7.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 0 7 = true := by decide

private def partition4_p4_n27 : Cover (PartitionObstruction 4) := .prune (.isolated 1)
private theorem partition4_p4_n27_ok :
    partition4_p4_n27.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 4 27 = true := by decide

private def partition4_p20_n11 : Cover (PartitionObstruction 4) := .prune (.transitive 0 3 1)
private theorem partition4_p20_n11_ok :
    partition4_p20_n11.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 20 11 = true := by decide

private def partition4_p12_n19 : Cover (PartitionObstruction 4) := .split 5
  (.full)
  (.prune (.transitive 0 3 2))
private theorem partition4_p12_n19_ok :
    partition4_p12_n19.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 12 19 = true := by decide

private def partition4_p28_n3 : Cover (PartitionObstruction 4) := .prune (.transitive 0 3 1)
private theorem partition4_p28_n3_ok :
    partition4_p28_n3.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 28 3 = true := by decide

private def partition4_p2_n29 : Cover (PartitionObstruction 4) := .prune (.isolated 1)
private theorem partition4_p2_n29_ok :
    partition4_p2_n29.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 2 29 = true := by decide

private def partition4_p18_n13 : Cover (PartitionObstruction 4) := .split 5
  (.full)
  (.prune (.transitive 0 2 3))
private theorem partition4_p18_n13_ok :
    partition4_p18_n13.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 18 13 = true := by decide

private def partition4_p10_n5 : Cover (PartitionObstruction 4) := .prune (.transitive 0 2 1)
private theorem partition4_p10_n5_ok :
    partition4_p10_n5.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 10 5 = true := by decide

private def partition4_p6_n25 : Cover (PartitionObstruction 4) := .prune (.isolated 1)
private theorem partition4_p6_n25_ok :
    partition4_p6_n25.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 6 25 = true := by decide

private def partition4_p22_n9 : Cover (PartitionObstruction 4) := .prune (.transitive 0 3 1)
private theorem partition4_p22_n9_ok :
    partition4_p22_n9.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 22 9 = true := by decide

private def partition4_p14_n1 : Cover (PartitionObstruction 4) := .prune (.transitive 0 2 1)
private theorem partition4_p14_n1_ok :
    partition4_p14_n1.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 14 1 = true := by decide

private def partition4_p1_n30 : Cover (PartitionObstruction 4) := .split 5
  (.prune (.isolated 2))
  (.full)
private theorem partition4_p1_n30_ok :
    partition4_p1_n30.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 1 30 = true := by decide

private def partition4_p17_n14 : Cover (PartitionObstruction 4) := .prune (.transitive 0 1 3)
private theorem partition4_p17_n14_ok :
    partition4_p17_n14.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 17 14 = true := by decide

private def partition4_p9_n6 : Cover (PartitionObstruction 4) := .prune (.transitive 0 1 2)
private theorem partition4_p9_n6_ok :
    partition4_p9_n6.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 9 6 = true := by decide

private def partition4_p5_n26 : Cover (PartitionObstruction 4) := .prune (.transitive 1 0 3)
private theorem partition4_p5_n26_ok :
    partition4_p5_n26.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 5 26 = true := by decide

private def partition4_p21_n10 : Cover (PartitionObstruction 4) := .split 5
  (.prune (.isolated 2))
  (.prune (.transitive 0 3 2))
private theorem partition4_p21_n10_ok :
    partition4_p21_n10.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 21 10 = true := by decide

private def partition4_p13_n2 : Cover (PartitionObstruction 4) := .prune (.transitive 0 1 2)
private theorem partition4_p13_n2_ok :
    partition4_p13_n2.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 13 2 = true := by decide

private def partition4_p3_n12 : Cover (PartitionObstruction 4) := .prune (.transitive 1 0 2)
private theorem partition4_p3_n12_ok :
    partition4_p3_n12.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 3 12 = true := by decide

private def partition4_p11_n20 : Cover (PartitionObstruction 4) := .split 5
  (.prune (.isolated 3))
  (.prune (.transitive 0 2 3))
private theorem partition4_p11_n20_ok :
    partition4_p11_n20.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 11 20 = true := by decide

private def partition4_p27_n4 : Cover (PartitionObstruction 4) := .prune (.transitive 0 1 3)
private theorem partition4_p27_n4_ok :
    partition4_p27_n4.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 27 4 = true := by decide

private def partition4_p7_n8 : Cover (PartitionObstruction 4) := .prune (.transitive 1 0 2)
private theorem partition4_p7_n8_ok :
    partition4_p7_n8.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 7 8 = true := by decide

private def partition4_p15_n16 : Cover (PartitionObstruction 4) := .prune (.transitive 1 0 3)
private theorem partition4_p15_n16_ok :
    partition4_p15_n16.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 15 16 = true := by decide

private def partition4_p31_n0 : Cover (PartitionObstruction 4) := .split 5
  (.prune (.transitive 2 0 3))
  (.full)
private theorem partition4_p31_n0_ok :
    partition4_p31_n0.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 31 0 = true := by decide

private def partition4_cover : Cover (PartitionObstruction 4) := .split 0 (.split 1 (.split 2 (partition4_p0_n7) (.split 3 (.split 4 (partition4_p4_n27) (partition4_p20_n11)) (.split 4 (partition4_p12_n19) (partition4_p28_n3)))) (.split 2 (.split 3 (.split 4 (partition4_p2_n29) (partition4_p18_n13)) (partition4_p10_n5)) (.split 3 (.split 4 (partition4_p6_n25) (partition4_p22_n9)) (partition4_p14_n1)))) (.split 1 (.split 2 (.split 3 (.split 4 (partition4_p1_n30) (partition4_p17_n14)) (partition4_p9_n6)) (.split 3 (.split 4 (partition4_p5_n26) (partition4_p21_n10)) (partition4_p13_n2))) (.split 2 (.split 3 (partition4_p3_n12) (.split 4 (partition4_p11_n20) (partition4_p27_n4))) (.split 3 (partition4_p7_n8) (.split 4 (partition4_p15_n16) (partition4_p31_n0)))))
private theorem partition4_cover_ok :
    partition4_cover.check 6 (verifyPartition 4 layouts4 normalizations4) (partitionReject) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (partition4_p0_n7_ok) (Cover.check_split (Cover.check_split (partition4_p4_n27_ok) (partition4_p20_n11_ok)) (Cover.check_split (partition4_p12_n19_ok) (partition4_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (partition4_p2_n29_ok) (partition4_p18_n13_ok)) (partition4_p10_n5_ok)) (Cover.check_split (Cover.check_split (partition4_p6_n25_ok) (partition4_p22_n9_ok)) (partition4_p14_n1_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (partition4_p1_n30_ok) (partition4_p17_n14_ok)) (partition4_p9_n6_ok)) (Cover.check_split (Cover.check_split (partition4_p5_n26_ok) (partition4_p21_n10_ok)) (partition4_p13_n2_ok))) (Cover.check_split (Cover.check_split (partition4_p3_n12_ok) (Cover.check_split (partition4_p11_n20_ok) (partition4_p27_n4_ok))) (Cover.check_split (partition4_p7_n8_ok) (Cover.check_split (partition4_p15_n16_ok) (partition4_p31_n0_ok)))))
theorem partition4_check : ∀ x : Fin 64, verifyPartition 4 layouts4 normalizations4 x.val = true :=
  partition_coverage layouts4 normalizations4 partition4_cover partition4_cover_ok

private def graph4_0_p0_n31 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.prune (0, 2, 0))
private theorem graph4_0_p0_n31_ok :
    graph4_0_p0_n31.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 0 31 = true := by decide

private def graph4_0_p16_n15 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p16_n15_ok :
    graph4_0_p16_n15.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 16 15 = true := by decide

private def graph4_0_p8_n7 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p8_n7_ok :
    graph4_0_p8_n7.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 8 7 = true := by decide

private def graph4_0_p4_n27 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p4_n27_ok :
    graph4_0_p4_n27.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 4 27 = true := by decide

private def graph4_0_p20_n11 : Cover (CountObstruction 4) := .prune (0, 3, 0)
private theorem graph4_0_p20_n11_ok :
    graph4_0_p20_n11.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 20 11 = true := by decide

private def graph4_0_p12_n19 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.prune (0, 2, 0))
private theorem graph4_0_p12_n19_ok :
    graph4_0_p12_n19.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 12 19 = true := by decide

private def graph4_0_p28_n3 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p28_n3_ok :
    graph4_0_p28_n3.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 28 3 = true := by decide

private def graph4_0_p2_n29 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p2_n29_ok :
    graph4_0_p2_n29.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 2 29 = true := by decide

private def graph4_0_p18_n13 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.prune (0, 2, 0))
private theorem graph4_0_p18_n13_ok :
    graph4_0_p18_n13.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 18 13 = true := by decide

private def graph4_0_p10_n5 : Cover (CountObstruction 4) := .prune (0, 2, 0)
private theorem graph4_0_p10_n5_ok :
    graph4_0_p10_n5.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 10 5 = true := by decide

private def graph4_0_p6_n9 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p6_n9_ok :
    graph4_0_p6_n9.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 6 9 = true := by decide

private def graph4_0_p14_n17 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p14_n17_ok :
    graph4_0_p14_n17.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 14 17 = true := by decide

private def graph4_0_p30_n1 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.prune (0, 2, 0))
private theorem graph4_0_p30_n1_ok :
    graph4_0_p30_n1.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 30 1 = true := by decide

private def graph4_0_p1_n30 : Cover (CountObstruction 4) := .split 5
  (.prune (0, 0, 2))
  (.full)
private theorem graph4_0_p1_n30_ok :
    graph4_0_p1_n30.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 1 30 = true := by decide

private def graph4_0_p17_n14 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p17_n14_ok :
    graph4_0_p17_n14.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 17 14 = true := by decide

private def graph4_0_p9_n6 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p9_n6_ok :
    graph4_0_p9_n6.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 9 6 = true := by decide

private def graph4_0_p5_n10 : Cover (CountObstruction 4) := .prune (0, 0, 2)
private theorem graph4_0_p5_n10_ok :
    graph4_0_p5_n10.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 5 10 = true := by decide

private def graph4_0_p13_n18 : Cover (CountObstruction 4) := .split 5
  (.prune (0, 0, 2))
  (.full)
private theorem graph4_0_p13_n18_ok :
    graph4_0_p13_n18.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 13 18 = true := by decide

private def graph4_0_p29_n2 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p29_n2_ok :
    graph4_0_p29_n2.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 29 2 = true := by decide

private def graph4_0_p3_n28 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p3_n28_ok :
    graph4_0_p3_n28.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 3 28 = true := by decide

private def graph4_0_p19_n12 : Cover (CountObstruction 4) := .split 5
  (.prune (0, 0, 2))
  (.full)
private theorem graph4_0_p19_n12_ok :
    graph4_0_p19_n12.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 19 12 = true := by decide

private def graph4_0_p11_n20 : Cover (CountObstruction 4) := .prune (0, 0, 3)
private theorem graph4_0_p11_n20_ok :
    graph4_0_p11_n20.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 11 20 = true := by decide

private def graph4_0_p27_n4 : Cover (CountObstruction 4) := .prune (0, 1, 0)
private theorem graph4_0_p27_n4_ok :
    graph4_0_p27_n4.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 27 4 = true := by decide

private def graph4_0_p7_n8 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p7_n8_ok :
    graph4_0_p7_n8.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 7 8 = true := by decide

private def graph4_0_p15_n16 : Cover (CountObstruction 4) := .prune (0, 0, 1)
private theorem graph4_0_p15_n16_ok :
    graph4_0_p15_n16.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 15 16 = true := by decide

private def graph4_0_p31_n0 : Cover (CountObstruction 4) := .split 5
  (.prune (0, 0, 2))
  (.full)
private theorem graph4_0_p31_n0_ok :
    graph4_0_p31_n0.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 31 0 = true := by decide

private def graph4_0_cover : Cover (CountObstruction 4) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph4_0_p0_n31) (graph4_0_p16_n15)) (graph4_0_p8_n7)) (.split 3 (.split 4 (graph4_0_p4_n27) (graph4_0_p20_n11)) (.split 4 (graph4_0_p12_n19) (graph4_0_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph4_0_p2_n29) (graph4_0_p18_n13)) (graph4_0_p10_n5)) (.split 3 (graph4_0_p6_n9) (.split 4 (graph4_0_p14_n17) (graph4_0_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph4_0_p1_n30) (graph4_0_p17_n14)) (graph4_0_p9_n6)) (.split 3 (graph4_0_p5_n10) (.split 4 (graph4_0_p13_n18) (graph4_0_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph4_0_p3_n28) (graph4_0_p19_n12)) (.split 4 (graph4_0_p11_n20) (graph4_0_p27_n4))) (.split 3 (graph4_0_p7_n8) (.split 4 (graph4_0_p15_n16) (graph4_0_p31_n0)))))
private theorem graph4_0_cover_ok :
    graph4_0_cover.check 6 (verifyGraph 4 layout4_0) (countReject layout4_0.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph4_0_p0_n31_ok) (graph4_0_p16_n15_ok)) (graph4_0_p8_n7_ok)) (Cover.check_split (Cover.check_split (graph4_0_p4_n27_ok) (graph4_0_p20_n11_ok)) (Cover.check_split (graph4_0_p12_n19_ok) (graph4_0_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph4_0_p2_n29_ok) (graph4_0_p18_n13_ok)) (graph4_0_p10_n5_ok)) (Cover.check_split (graph4_0_p6_n9_ok) (Cover.check_split (graph4_0_p14_n17_ok) (graph4_0_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph4_0_p1_n30_ok) (graph4_0_p17_n14_ok)) (graph4_0_p9_n6_ok)) (Cover.check_split (graph4_0_p5_n10_ok) (Cover.check_split (graph4_0_p13_n18_ok) (graph4_0_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph4_0_p3_n28_ok) (graph4_0_p19_n12_ok)) (Cover.check_split (graph4_0_p11_n20_ok) (graph4_0_p27_n4_ok))) (Cover.check_split (graph4_0_p7_n8_ok) (Cover.check_split (graph4_0_p15_n16_ok) (graph4_0_p31_n0_ok)))))
theorem graph4_0_check : ∀ x : Fin 64, verifyGraph 4 layout4_0 x.val = true :=
  graph_coverage layout4_0 graph4_0_cover graph4_0_cover_ok

private def graph4_1_p0_n31 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p0_n31_ok :
    graph4_1_p0_n31.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 0 31 = true := by decide

private def graph4_1_p16_n15 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p16_n15_ok :
    graph4_1_p16_n15.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 16 15 = true := by decide

private def graph4_1_p8_n7 : Cover (CountObstruction 4) := .prune (2, 1, 0)
private theorem graph4_1_p8_n7_ok :
    graph4_1_p8_n7.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 8 7 = true := by decide

private def graph4_1_p4_n11 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p4_n11_ok :
    graph4_1_p4_n11.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 4 11 = true := by decide

private def graph4_1_p12_n19 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p12_n19_ok :
    graph4_1_p12_n19.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 12 19 = true := by decide

private def graph4_1_p28_n3 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p28_n3_ok :
    graph4_1_p28_n3.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 28 3 = true := by decide

private def graph4_1_p2_n29 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p2_n29_ok :
    graph4_1_p2_n29.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 2 29 = true := by decide

private def graph4_1_p18_n13 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p18_n13_ok :
    graph4_1_p18_n13.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 18 13 = true := by decide

private def graph4_1_p10_n5 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p10_n5_ok :
    graph4_1_p10_n5.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 10 5 = true := by decide

private def graph4_1_p6_n9 : Cover (CountObstruction 4) := .prune (2, 0, 1)
private theorem graph4_1_p6_n9_ok :
    graph4_1_p6_n9.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 6 9 = true := by decide

private def graph4_1_p14_n17 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p14_n17_ok :
    graph4_1_p14_n17.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 14 17 = true := by decide

private def graph4_1_p30_n1 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p30_n1_ok :
    graph4_1_p30_n1.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 30 1 = true := by decide

private def graph4_1_p1_n30 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p1_n30_ok :
    graph4_1_p1_n30.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 1 30 = true := by decide

private def graph4_1_p17_n14 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p17_n14_ok :
    graph4_1_p17_n14.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 17 14 = true := by decide

private def graph4_1_p9_n6 : Cover (CountObstruction 4) := .prune (2, 1, 0)
private theorem graph4_1_p9_n6_ok :
    graph4_1_p9_n6.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 9 6 = true := by decide

private def graph4_1_p5_n10 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p5_n10_ok :
    graph4_1_p5_n10.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 5 10 = true := by decide

private def graph4_1_p13_n18 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p13_n18_ok :
    graph4_1_p13_n18.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 13 18 = true := by decide

private def graph4_1_p29_n2 : Cover (CountObstruction 4) := .prune (0, 3, 2)
private theorem graph4_1_p29_n2_ok :
    graph4_1_p29_n2.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 29 2 = true := by decide

private def graph4_1_p3_n28 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p3_n28_ok :
    graph4_1_p3_n28.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 3 28 = true := by decide

private def graph4_1_p19_n12 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p19_n12_ok :
    graph4_1_p19_n12.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 19 12 = true := by decide

private def graph4_1_p11_n4 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p11_n4_ok :
    graph4_1_p11_n4.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 11 4 = true := by decide

private def graph4_1_p7_n8 : Cover (CountObstruction 4) := .prune (2, 0, 1)
private theorem graph4_1_p7_n8_ok :
    graph4_1_p7_n8.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 7 8 = true := by decide

private def graph4_1_p15_n16 : Cover (CountObstruction 4) := .prune (0, 2, 3)
private theorem graph4_1_p15_n16_ok :
    graph4_1_p15_n16.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 15 16 = true := by decide

private def graph4_1_p31_n0 : Cover (CountObstruction 4) := .split 5
  (.full)
  (.full)
private theorem graph4_1_p31_n0_ok :
    graph4_1_p31_n0.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 31 0 = true := by decide

private def graph4_1_cover : Cover (CountObstruction 4) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph4_1_p0_n31) (graph4_1_p16_n15)) (graph4_1_p8_n7)) (.split 3 (graph4_1_p4_n11) (.split 4 (graph4_1_p12_n19) (graph4_1_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph4_1_p2_n29) (graph4_1_p18_n13)) (graph4_1_p10_n5)) (.split 3 (graph4_1_p6_n9) (.split 4 (graph4_1_p14_n17) (graph4_1_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph4_1_p1_n30) (graph4_1_p17_n14)) (graph4_1_p9_n6)) (.split 3 (graph4_1_p5_n10) (.split 4 (graph4_1_p13_n18) (graph4_1_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph4_1_p3_n28) (graph4_1_p19_n12)) (graph4_1_p11_n4)) (.split 3 (graph4_1_p7_n8) (.split 4 (graph4_1_p15_n16) (graph4_1_p31_n0)))))
private theorem graph4_1_cover_ok :
    graph4_1_cover.check 6 (verifyGraph 4 layout4_1) (countReject layout4_1.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph4_1_p0_n31_ok) (graph4_1_p16_n15_ok)) (graph4_1_p8_n7_ok)) (Cover.check_split (graph4_1_p4_n11_ok) (Cover.check_split (graph4_1_p12_n19_ok) (graph4_1_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph4_1_p2_n29_ok) (graph4_1_p18_n13_ok)) (graph4_1_p10_n5_ok)) (Cover.check_split (graph4_1_p6_n9_ok) (Cover.check_split (graph4_1_p14_n17_ok) (graph4_1_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph4_1_p1_n30_ok) (graph4_1_p17_n14_ok)) (graph4_1_p9_n6_ok)) (Cover.check_split (graph4_1_p5_n10_ok) (Cover.check_split (graph4_1_p13_n18_ok) (graph4_1_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph4_1_p3_n28_ok) (graph4_1_p19_n12_ok)) (graph4_1_p11_n4_ok)) (Cover.check_split (graph4_1_p7_n8_ok) (Cover.check_split (graph4_1_p15_n16_ok) (graph4_1_p31_n0_ok)))))
theorem graph4_1_check : ∀ x : Fin 64, verifyGraph 4 layout4_1 x.val = true :=
  graph_coverage layout4_1 graph4_1_cover graph4_1_cover_ok

def layout5_0 : Layout 5 := ⟨1023, [(0, 0), (10793980532273474774162, 220), (2288323872841976652122404, 1023)], [
  (0, []),
  (220, []),
  (234, [(2, 3)]),
  (316, [(3, 4)]),
  (358, [(2, 3), (2, 4)]),
  (425, [(1, 3), (2, 1)]),
  (453, [(1, 3), (2, 1), (2, 4)]),
  (570, [(2, 4), (3, 2)]),
  (598, [(2, 4)]),
  (665, [(1, 3)]),
  (707, [(1, 3), (2, 4)]),
  (789, [(1, 3), (1, 4)]),
  (803, [(1, 3), (2, 4), (1, 2)]),
  (1023, [])
]⟩

def layout5_1 : Layout 5 := ⟨897, [(0, 0), (168331691434784601600, 126), (5312824422814936203264, 1), (226673591177899741347986, 896), (231986415600714677551250, 897), (685501929647478631577088, 127), (1586883469935792347494034, 1022), (2272217067891836194469522, 1023)], [
  (0, []),
  (1, []),
  (126, []),
  (127, []),
  (896, []),
  (897, []),
  (1022, []),
  (1023, [])
]⟩

def layouts5 : List (Layout 5) := [layout5_0, layout5_1]

def normalizations5 : List (Normalization 5) := [
  (184, 1, [(1, 2), (1, 3), (1, 4)]),
  (198, 1, [(0, 2), (1, 0), (1, 3), (1, 4)]),
  (201, 1, [(0, 2), (1, 3)]),
  (293, 1, [(0, 2), (1, 3), (1, 4)]),
  (298, 1, [(0, 2), (1, 0), (1, 3)]),
  (340, 1, [(1, 2), (1, 3)]),
  (531, 1, [(0, 2), (1, 3), (0, 4), (1, 0)]),
  (540, 1, [(0, 2), (1, 0)]),
  (610, 1, [(1, 2)]),
  (897, 1, []),
  (1023, 0, [])
]

private def partition5_p0_n15 : Cover (PartitionObstruction 5) := .prune (.isolated 0)
private theorem partition5_p0_n15_ok :
    partition5_p0_n15.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 0 15 = true := by decide

private def partition5_p8_n23 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.prune (.transitive 0 4 1)))
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.prune (.transitive 0 4 2)))
      (.prune (.transitive 1 3 2)))
    (.prune (.transitive 0 4 1)))
private theorem partition5_p8_n23_ok :
    partition5_p8_n23.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 8 23 = true := by decide

private def partition5_p24_n7 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (.isolated 3))
          (.prune (.transitive 0 4 3)))
        (.prune (.transitive 0 4 2)))
      (.prune (.transitive 1 2 3)))
    (.prune (.transitive 0 4 1)))
  (.split 6
    (.split 7
      (.prune (.transitive 2 1 3))
      (.split 8
        (.split 9
          (.full)
          (.prune (.transitive 0 4 3)))
        (.prune (.transitive 0 4 2))))
    (.prune (.transitive 0 4 1)))
private theorem partition5_p24_n7_ok :
    partition5_p24_n7.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 24 7 = true := by decide

private def partition5_p4_n27 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.prune (.transitive 1 4 2)))
      (.prune (.transitive 0 3 2))))
  (.prune (.transitive 0 3 1))
private theorem partition5_p4_n27_ok :
    partition5_p4_n27.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 4 27 = true := by decide

private def partition5_p20_n11 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (.isolated 4))
          (.prune (.transitive 0 3 4)))
        (.prune (.transitive 1 2 4)))
      (.prune (.transitive 0 3 2)))
    (.split 7
      (.split 8
        (.prune (.transitive 2 1 4))
        (.split 9
          (.full)
          (.prune (.transitive 0 3 4))))
      (.prune (.transitive 0 3 2))))
  (.prune (.transitive 0 3 1))
private theorem partition5_p20_n11_ok :
    partition5_p20_n11.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 20 11 = true := by decide

private def partition5_p12_n19 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.prune (.transitive 0 4 1)))
  (.prune (.transitive 0 3 1))
private theorem partition5_p12_n19_ok :
    partition5_p12_n19.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 12 19 = true := by decide

private def partition5_p28_n3 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 3 0 4))
          (.full))
        (.prune (.transitive 0 4 2)))
      (.prune (.transitive 0 3 2)))
    (.prune (.transitive 0 4 1)))
  (.prune (.transitive 0 3 1))
private theorem partition5_p28_n3_ok :
    partition5_p28_n3.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 28 3 = true := by decide

private def partition5_p2_n29 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.isolated 3))
          (.prune (.transitive 1 4 3)))
        (.prune (.transitive 0 2 4)))
      (.prune (.transitive 0 2 3))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (.isolated 4))
          (.prune (.transitive 1 3 4)))
        (.prune (.transitive 0 2 4)))
      (.prune (.transitive 0 2 3)))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 3 1 4))
          (.full))
        (.prune (.transitive 0 2 4)))
      (.prune (.transitive 0 2 3))))
private theorem partition5_p2_n29_ok :
    partition5_p2_n29.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 2 29 = true := by decide

private def partition5_p18_n13 : Cover (PartitionObstruction 5) := .prune (.transitive 0 2 1)
private theorem partition5_p18_n13_ok :
    partition5_p18_n13.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 18 13 = true := by decide

private def partition5_p10_n21 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.prune (.transitive 0 4 1)))
  (.split 6
    (.split 7
      (.split 8
        (.prune (.transitive 2 0 4))
        (.split 9
          (.full)
          (.prune (.transitive 0 4 3))))
      (.prune (.transitive 0 2 3)))
    (.prune (.transitive 0 4 1)))
private theorem partition5_p10_n21_ok :
    partition5_p10_n21.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 10 21 = true := by decide

private def partition5_p26_n5 : Cover (PartitionObstruction 5) := .prune (.transitive 0 2 1)
private theorem partition5_p26_n5_ok :
    partition5_p26_n5.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 26 5 = true := by decide

private def partition5_p6_n25 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.split 7
      (.prune (.transitive 2 0 3))
      (.split 8
        (.split 9
          (.full)
          (.prune (.transitive 0 3 4)))
        (.prune (.transitive 0 2 4)))))
  (.prune (.transitive 0 3 1))
private theorem partition5_p6_n25_ok :
    partition5_p6_n25.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 6 25 = true := by decide

private def partition5_p22_n9 : Cover (PartitionObstruction 5) := .prune (.transitive 0 2 1)
private theorem partition5_p22_n9_ok :
    partition5_p22_n9.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 22 9 = true := by decide

private def partition5_p14_n17 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.isolated 1))
    (.prune (.transitive 0 4 1)))
  (.prune (.transitive 0 3 1))
private theorem partition5_p14_n17_ok :
    partition5_p14_n17.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 14 17 = true := by decide

private def partition5_p30_n1 : Cover (PartitionObstruction 5) := .prune (.transitive 0 2 1)
private theorem partition5_p30_n1_ok :
    partition5_p30_n1.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 30 1 = true := by decide

private def partition5_p1_n30 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.split 9
          (.prune (.isolated 3))
          (.prune (.transitive 2 4 3))))
      (.split 8
        (.split 9
          (.prune (.isolated 4))
          (.prune (.transitive 2 3 4)))
        (.split 9
          (.prune (.transitive 3 2 4))
          (.full))))
    (.prune (.transitive 0 1 4)))
  (.prune (.transitive 0 1 3))
private theorem partition5_p1_n30_ok :
    partition5_p1_n30.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 1 30 = true := by decide

private def partition5_p17_n14 : Cover (PartitionObstruction 5) := .prune (.transitive 0 1 2)
private theorem partition5_p17_n14_ok :
    partition5_p17_n14.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 17 14 = true := by decide

private def partition5_p9_n22 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.transitive 1 0 4))
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.prune (.transitive 0 4 2)))
      (.split 8
        (.split 9
          (.full)
          (.prune (.transitive 0 4 3)))
        (.prune (.transitive 0 4 2)))))
  (.prune (.transitive 0 1 3))
private theorem partition5_p9_n22_ok :
    partition5_p9_n22.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 9 22 = true := by decide

private def partition5_p25_n6 : Cover (PartitionObstruction 5) := .prune (.transitive 0 1 2)
private theorem partition5_p25_n6_ok :
    partition5_p25_n6.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 25 6 = true := by decide

private def partition5_p5_n26 : Cover (PartitionObstruction 5) := .split 5
  (.prune (.transitive 1 0 3))
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.split 9
          (.full)
          (.prune (.transitive 0 3 4))))
      (.prune (.transitive 0 3 2)))
    (.prune (.transitive 0 1 4)))
private theorem partition5_p5_n26_ok :
    partition5_p5_n26.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 5 26 = true := by decide

private def partition5_p21_n10 : Cover (PartitionObstruction 5) := .prune (.transitive 0 1 2)
private theorem partition5_p21_n10_ok :
    partition5_p21_n10.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 21 10 = true := by decide

private def partition5_p13_n18 : Cover (PartitionObstruction 5) := .split 5
  (.prune (.transitive 1 0 3))
  (.split 6
    (.prune (.transitive 1 0 4))
    (.split 7
      (.split 8
        (.prune (.isolated 2))
        (.prune (.transitive 0 4 2)))
      (.prune (.transitive 0 3 2))))
private theorem partition5_p13_n18_ok :
    partition5_p13_n18.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 13 18 = true := by decide

private def partition5_p29_n2 : Cover (PartitionObstruction 5) := .prune (.transitive 0 1 2)
private theorem partition5_p29_n2_ok :
    partition5_p29_n2.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 29 2 = true := by decide

private def partition5_p3_n28 : Cover (PartitionObstruction 5) := .prune (.transitive 1 0 2)
private theorem partition5_p3_n28_ok :
    partition5_p3_n28.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 3 28 = true := by decide

private def partition5_p19_n12 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (.isolated 3))
          (.full))
        (.prune (.transitive 0 2 4)))
      (.prune (.transitive 0 2 3)))
    (.prune (.transitive 0 1 4)))
  (.prune (.transitive 0 1 3))
private theorem partition5_p19_n12_ok :
    partition5_p19_n12.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 19 12 = true := by decide

private def partition5_p11_n20 : Cover (PartitionObstruction 5) := .prune (.transitive 1 0 2)
private theorem partition5_p11_n20_ok :
    partition5_p11_n20.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 11 20 = true := by decide

private def partition5_p27_n4 : Cover (PartitionObstruction 5) := .split 5
  (.split 6
    (.prune (.transitive 1 0 4))
    (.split 7
      (.split 8
        (.prune (.transitive 2 0 4))
        (.split 9
          (.prune (.isolated 3))
          (.prune (.transitive 0 4 3))))
      (.prune (.transitive 0 2 3))))
  (.prune (.transitive 0 1 3))
private theorem partition5_p27_n4_ok :
    partition5_p27_n4.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 27 4 = true := by decide

private def partition5_p7_n24 : Cover (PartitionObstruction 5) := .prune (.transitive 1 0 2)
private theorem partition5_p7_n24_ok :
    partition5_p7_n24.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 7 24 = true := by decide

private def partition5_p23_n8 : Cover (PartitionObstruction 5) := .split 5
  (.prune (.transitive 1 0 3))
  (.split 6
    (.split 7
      (.prune (.transitive 2 0 3))
      (.split 8
        (.split 9
          (.prune (.isolated 4))
          (.prune (.transitive 0 3 4)))
        (.prune (.transitive 0 2 4))))
    (.prune (.transitive 0 1 4)))
private theorem partition5_p23_n8_ok :
    partition5_p23_n8.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 23 8 = true := by decide

private def partition5_p15_n16 : Cover (PartitionObstruction 5) := .prune (.transitive 1 0 2)
private theorem partition5_p15_n16_ok :
    partition5_p15_n16.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 15 16 = true := by decide

private def partition5_p31_n0 : Cover (PartitionObstruction 5) := .split 5
  (.prune (.transitive 1 0 3))
  (.split 6
    (.prune (.transitive 1 0 4))
    (.split 7
      (.prune (.transitive 2 0 3))
      (.split 8
        (.prune (.transitive 2 0 4))
        (.split 9
          (.prune (.transitive 3 0 4))
          (.full)))))
private theorem partition5_p31_n0_ok :
    partition5_p31_n0.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 31 0 = true := by decide

private def partition5_cover : Cover (PartitionObstruction 5) := .split 0 (.split 1 (.split 2 (.split 3 (partition5_p0_n15) (.split 4 (partition5_p8_n23) (partition5_p24_n7))) (.split 3 (.split 4 (partition5_p4_n27) (partition5_p20_n11)) (.split 4 (partition5_p12_n19) (partition5_p28_n3)))) (.split 2 (.split 3 (.split 4 (partition5_p2_n29) (partition5_p18_n13)) (.split 4 (partition5_p10_n21) (partition5_p26_n5))) (.split 3 (.split 4 (partition5_p6_n25) (partition5_p22_n9)) (.split 4 (partition5_p14_n17) (partition5_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (partition5_p1_n30) (partition5_p17_n14)) (.split 4 (partition5_p9_n22) (partition5_p25_n6))) (.split 3 (.split 4 (partition5_p5_n26) (partition5_p21_n10)) (.split 4 (partition5_p13_n18) (partition5_p29_n2)))) (.split 2 (.split 3 (.split 4 (partition5_p3_n28) (partition5_p19_n12)) (.split 4 (partition5_p11_n20) (partition5_p27_n4))) (.split 3 (.split 4 (partition5_p7_n24) (partition5_p23_n8)) (.split 4 (partition5_p15_n16) (partition5_p31_n0)))))
private theorem partition5_cover_ok :
    partition5_cover.check 10 (verifyPartition 5 layouts5 normalizations5) (partitionReject) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (partition5_p0_n15_ok) (Cover.check_split (partition5_p8_n23_ok) (partition5_p24_n7_ok))) (Cover.check_split (Cover.check_split (partition5_p4_n27_ok) (partition5_p20_n11_ok)) (Cover.check_split (partition5_p12_n19_ok) (partition5_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (partition5_p2_n29_ok) (partition5_p18_n13_ok)) (Cover.check_split (partition5_p10_n21_ok) (partition5_p26_n5_ok))) (Cover.check_split (Cover.check_split (partition5_p6_n25_ok) (partition5_p22_n9_ok)) (Cover.check_split (partition5_p14_n17_ok) (partition5_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (partition5_p1_n30_ok) (partition5_p17_n14_ok)) (Cover.check_split (partition5_p9_n22_ok) (partition5_p25_n6_ok))) (Cover.check_split (Cover.check_split (partition5_p5_n26_ok) (partition5_p21_n10_ok)) (Cover.check_split (partition5_p13_n18_ok) (partition5_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (partition5_p3_n28_ok) (partition5_p19_n12_ok)) (Cover.check_split (partition5_p11_n20_ok) (partition5_p27_n4_ok))) (Cover.check_split (Cover.check_split (partition5_p7_n24_ok) (partition5_p23_n8_ok)) (Cover.check_split (partition5_p15_n16_ok) (partition5_p31_n0_ok)))))
theorem partition5_check : ∀ x : Fin 1024, verifyPartition 5 layouts5 normalizations5 x.val = true :=
  partition_coverage layouts5 normalizations5 partition5_cover partition5_cover_ok

private def graph5_0_p0_n31 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.full)
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p0_n31_ok :
    graph5_0_p0_n31.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 0 31 = true := by decide

private def graph5_0_p16_n15 : Cover (CountObstruction 5) := .prune (0, 1, 0)
private theorem graph5_0_p16_n15_ok :
    graph5_0_p16_n15.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 16 15 = true := by decide

private def graph5_0_p8_n23 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.prune (0, 4, 0)))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.prune (0, 4, 0)))
      (.prune (0, 3, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p8_n23_ok :
    graph5_0_p8_n23.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 8 23 = true := by decide

private def graph5_0_p24_n7 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0)))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p24_n7_ok :
    graph5_0_p24_n7.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 24 7 = true := by decide

private def graph5_0_p4_n27 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.prune (0, 4, 0)))
      (.prune (0, 3, 0))))
  (.prune (0, 3, 0))
private theorem graph5_0_p4_n27_ok :
    graph5_0_p4_n27.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 4 27 = true := by decide

private def graph5_0_p20_n11 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p20_n11_ok :
    graph5_0_p20_n11.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 20 11 = true := by decide

private def graph5_0_p12_n19 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.prune (0, 3, 0))))
private theorem graph5_0_p12_n19_ok :
    graph5_0_p12_n19.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 12 19 = true := by decide

private def graph5_0_p28_n3 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.prune (0, 4, 0)))
      (.split 8
        (.split 9
          (.full)
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.full)
          (.prune (0, 3, 0))))
      (.prune (0, 3, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p28_n3_ok :
    graph5_0_p28_n3.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 28 3 = true := by decide

private def graph5_0_p2_n29 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0)))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p2_n29_ok :
    graph5_0_p2_n29.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 2 29 = true := by decide

private def graph5_0_p18_n13 : Cover (CountObstruction 5) := .prune (0, 2, 0)
private theorem graph5_0_p18_n13_ok :
    graph5_0_p18_n13.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 18 13 = true := by decide

private def graph5_0_p10_n21 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.prune (0, 4, 0)))
      (.split 8
        (.split 9
          (.full)
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))))
private theorem graph5_0_p10_n21_ok :
    graph5_0_p10_n21.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 10 21 = true := by decide

private def graph5_0_p26_n5 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 3))
      (.prune (0, 2, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.full))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p26_n5_ok :
    graph5_0_p26_n5.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 26 5 = true := by decide

private def graph5_0_p6_n25 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.full)
          (.prune (0, 3, 0))))
      (.prune (0, 3, 0))))
private theorem graph5_0_p6_n25_ok :
    graph5_0_p6_n25.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 6 25 = true := by decide

private def graph5_0_p22_n9 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.full))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 4))
        (.prune (0, 2, 0)))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p22_n9_ok :
    graph5_0_p22_n9.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 22 9 = true := by decide

private def graph5_0_p14_n17 : Cover (CountObstruction 5) := .prune (0, 0, 1)
private theorem graph5_0_p14_n17_ok :
    graph5_0_p14_n17.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 14 17 = true := by decide

private def graph5_0_p30_n1 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0))))
      (.split 8
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0)))))
private theorem graph5_0_p30_n1_ok :
    graph5_0_p30_n1.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 30 1 = true := by decide

private def graph5_0_p1_n30 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0))))
      (.split 8
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0)))
        (.prune (0, 2, 0))))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p1_n30_ok :
    graph5_0_p1_n30.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 1 30 = true := by decide

private def graph5_0_p17_n14 : Cover (CountObstruction 5) := .prune (0, 1, 0)
private theorem graph5_0_p17_n14_ok :
    graph5_0_p17_n14.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 17 14 = true := by decide

private def graph5_0_p9_n22 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.prune (0, 4, 0)))))
  (.split 6
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.full)
          (.prune (0, 3, 0)))))
    (.prune (0, 1, 0)))
private theorem graph5_0_p9_n22_ok :
    graph5_0_p9_n22.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 9 22 = true := by decide

private def graph5_0_p25_n6 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 3))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.full))
        (.prune (0, 2, 0))))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p25_n6_ok :
    graph5_0_p25_n6.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 25 6 = true := by decide

private def graph5_0_p5_n26 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.full)
          (.prune (0, 3, 0))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 2))
      (.prune (0, 3, 0)))
    (.prune (0, 1, 0)))
private theorem graph5_0_p5_n26_ok :
    graph5_0_p5_n26.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 5 26 = true := by decide

private def graph5_0_p21_n10 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.full)))
      (.split 8
        (.prune (0, 0, 4))
        (.prune (0, 2, 0))))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p21_n10_ok :
    graph5_0_p21_n10.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 21 10 = true := by decide

private def graph5_0_p13_n18 : Cover (CountObstruction 5) := .prune (0, 0, 2)
private theorem graph5_0_p13_n18_ok :
    graph5_0_p13_n18.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 13 18 = true := by decide

private def graph5_0_p29_n2 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0)))))
    (.prune (0, 1, 0)))
private theorem graph5_0_p29_n2_ok :
    graph5_0_p29_n2.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 29 2 = true := by decide

private def graph5_0_p3_n28 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 3))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.full))
        (.prune (0, 2, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.full)))
      (.split 8
        (.prune (0, 0, 4))
        (.prune (0, 2, 0))))
    (.prune (0, 1, 0)))
private theorem graph5_0_p3_n28_ok :
    graph5_0_p3_n28.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 3 28 = true := by decide

private def graph5_0_p19_n12 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 3))
      (.prune (0, 2, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph5_0_p19_n12_ok :
    graph5_0_p19_n12.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 19 12 = true := by decide

private def graph5_0_p11_n20 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.prune (0, 4, 0))))))
private theorem graph5_0_p11_n20_ok :
    graph5_0_p11_n20.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 11 20 = true := by decide

private def graph5_0_p27_n4 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 3))
  (.split 6
    (.split 7
      (.prune (0, 0, 3))
      (.split 8
        (.prune (0, 0, 4))
        (.prune (0, 2, 0))))
    (.prune (0, 1, 0)))
private theorem graph5_0_p27_n4_ok :
    graph5_0_p27_n4.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 27 4 = true := by decide

private def graph5_0_p7_n24 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 4))
          (.prune (0, 3, 0))))))
private theorem graph5_0_p7_n24_ok :
    graph5_0_p7_n24.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 7 24 = true := by decide

private def graph5_0_p23_n8 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 3))
      (.split 8
        (.prune (0, 0, 4))
        (.prune (0, 2, 0)))))
  (.split 6
    (.prune (0, 0, 4))
    (.prune (0, 1, 0)))
private theorem graph5_0_p23_n8_ok :
    graph5_0_p23_n8.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 23 8 = true := by decide

private def graph5_0_p15_n16 : Cover (CountObstruction 5) := .prune (0, 0, 1)
private theorem graph5_0_p15_n16_ok :
    graph5_0_p15_n16.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 15 16 = true := by decide

private def graph5_0_p31_n0 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 2))
      (.split 8
        (.prune (0, 0, 2))
        (.split 9
          (.prune (0, 0, 3))
          (.full)))))
private theorem graph5_0_p31_n0_ok :
    graph5_0_p31_n0.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 31 0 = true := by decide

private def graph5_0_cover : Cover (CountObstruction 5) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph5_0_p0_n31) (graph5_0_p16_n15)) (.split 4 (graph5_0_p8_n23) (graph5_0_p24_n7))) (.split 3 (.split 4 (graph5_0_p4_n27) (graph5_0_p20_n11)) (.split 4 (graph5_0_p12_n19) (graph5_0_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph5_0_p2_n29) (graph5_0_p18_n13)) (.split 4 (graph5_0_p10_n21) (graph5_0_p26_n5))) (.split 3 (.split 4 (graph5_0_p6_n25) (graph5_0_p22_n9)) (.split 4 (graph5_0_p14_n17) (graph5_0_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph5_0_p1_n30) (graph5_0_p17_n14)) (.split 4 (graph5_0_p9_n22) (graph5_0_p25_n6))) (.split 3 (.split 4 (graph5_0_p5_n26) (graph5_0_p21_n10)) (.split 4 (graph5_0_p13_n18) (graph5_0_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph5_0_p3_n28) (graph5_0_p19_n12)) (.split 4 (graph5_0_p11_n20) (graph5_0_p27_n4))) (.split 3 (.split 4 (graph5_0_p7_n24) (graph5_0_p23_n8)) (.split 4 (graph5_0_p15_n16) (graph5_0_p31_n0)))))
private theorem graph5_0_cover_ok :
    graph5_0_cover.check 10 (verifyGraph 5 layout5_0) (countReject layout5_0.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph5_0_p0_n31_ok) (graph5_0_p16_n15_ok)) (Cover.check_split (graph5_0_p8_n23_ok) (graph5_0_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph5_0_p4_n27_ok) (graph5_0_p20_n11_ok)) (Cover.check_split (graph5_0_p12_n19_ok) (graph5_0_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph5_0_p2_n29_ok) (graph5_0_p18_n13_ok)) (Cover.check_split (graph5_0_p10_n21_ok) (graph5_0_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph5_0_p6_n25_ok) (graph5_0_p22_n9_ok)) (Cover.check_split (graph5_0_p14_n17_ok) (graph5_0_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph5_0_p1_n30_ok) (graph5_0_p17_n14_ok)) (Cover.check_split (graph5_0_p9_n22_ok) (graph5_0_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph5_0_p5_n26_ok) (graph5_0_p21_n10_ok)) (Cover.check_split (graph5_0_p13_n18_ok) (graph5_0_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph5_0_p3_n28_ok) (graph5_0_p19_n12_ok)) (Cover.check_split (graph5_0_p11_n20_ok) (graph5_0_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph5_0_p7_n24_ok) (graph5_0_p23_n8_ok)) (Cover.check_split (graph5_0_p15_n16_ok) (graph5_0_p31_n0_ok)))))
theorem graph5_0_check : ∀ x : Fin 1024, verifyGraph 5 layout5_0 x.val = true :=
  graph_coverage layout5_0 graph5_0_cover graph5_0_cover_ok

private def graph5_1_p0_n31 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.full)
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.prune (2, 4, 2))))
      (.split 8
        (.split 9
          (.prune (2, 2, 4))
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.full))))
    (.prune (0, 4, 2)))
  (.prune (0, 3, 2))
private theorem graph5_1_p0_n31_ok :
    graph5_1_p0_n31.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 0 31 = true := by decide

private def graph5_1_p16_n15 : Cover (CountObstruction 5) := .prune (2, 1, 0)
private theorem graph5_1_p16_n15_ok :
    graph5_1_p16_n15.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 16 15 = true := by decide

private def graph5_1_p8_n23 : Cover (CountObstruction 5) := .prune (0, 4, 2)
private theorem graph5_1_p8_n23_ok :
    graph5_1_p8_n23.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 8 23 = true := by decide

private def graph5_1_p24_n7 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.prune (2, 1, 0))
private theorem graph5_1_p24_n7_ok :
    graph5_1_p24_n7.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 24 7 = true := by decide

private def graph5_1_p4_n27 : Cover (CountObstruction 5) := .prune (0, 3, 2)
private theorem graph5_1_p4_n27_ok :
    graph5_1_p4_n27.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 4 27 = true := by decide

private def graph5_1_p20_n11 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 2, 4))
    (.prune (2, 1, 0)))
  (.prune (0, 3, 2))
private theorem graph5_1_p20_n11_ok :
    graph5_1_p20_n11.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 20 11 = true := by decide

private def graph5_1_p12_n19 : Cover (CountObstruction 5) := .prune (0, 3, 2)
private theorem graph5_1_p12_n19_ok :
    graph5_1_p12_n19.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 12 19 = true := by decide

private def graph5_1_p28_n3 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 4, 2)))
  (.prune (0, 3, 2))
private theorem graph5_1_p28_n3_ok :
    graph5_1_p28_n3.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 28 3 = true := by decide

private def graph5_1_p2_n29 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (0, 2, 4))
    (.prune (2, 1, 0)))
private theorem graph5_1_p2_n29_ok :
    graph5_1_p2_n29.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 2 29 = true := by decide

private def graph5_1_p18_n13 : Cover (CountObstruction 5) := .prune (0, 2, 3)
private theorem graph5_1_p18_n13_ok :
    graph5_1_p18_n13.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 18 13 = true := by decide

private def graph5_1_p10_n21 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 4, 2)))
private theorem graph5_1_p10_n21_ok :
    graph5_1_p10_n21.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 10 21 = true := by decide

private def graph5_1_p26_n5 : Cover (CountObstruction 5) := .prune (0, 2, 3)
private theorem graph5_1_p26_n5_ok :
    graph5_1_p26_n5.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 26 5 = true := by decide

private def graph5_1_p6_n25 : Cover (CountObstruction 5) := .split 5
  (.prune (2, 0, 1))
  (.prune (0, 3, 2))
private theorem graph5_1_p6_n25_ok :
    graph5_1_p6_n25.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 6 25 = true := by decide

private def graph5_1_p22_n9 : Cover (CountObstruction 5) := .prune (0, 2, 4)
private theorem graph5_1_p22_n9_ok :
    graph5_1_p22_n9.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 22 9 = true := by decide

private def graph5_1_p14_n17 : Cover (CountObstruction 5) := .prune (2, 0, 1)
private theorem graph5_1_p14_n17_ok :
    graph5_1_p14_n17.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 14 17 = true := by decide

private def graph5_1_p30_n1 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (0, 2, 4))
    (.split 7
      (.split 8
        (.split 9
          (.full)
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.prune (2, 4, 2))))
      (.split 8
        (.split 9
          (.prune (2, 2, 4))
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.full)))))
private theorem graph5_1_p30_n1_ok :
    graph5_1_p30_n1.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 30 1 = true := by decide

private def graph5_1_p1_n30 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.full)
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.prune (2, 4, 2))))
      (.split 8
        (.split 9
          (.prune (2, 2, 4))
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.full))))
    (.prune (0, 4, 2)))
  (.prune (0, 3, 2))
private theorem graph5_1_p1_n30_ok :
    graph5_1_p1_n30.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 1 30 = true := by decide

private def graph5_1_p17_n14 : Cover (CountObstruction 5) := .prune (2, 1, 0)
private theorem graph5_1_p17_n14_ok :
    graph5_1_p17_n14.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 17 14 = true := by decide

private def graph5_1_p9_n22 : Cover (CountObstruction 5) := .prune (0, 4, 2)
private theorem graph5_1_p9_n22_ok :
    graph5_1_p9_n22.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 9 22 = true := by decide

private def graph5_1_p25_n6 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.prune (2, 1, 0))
private theorem graph5_1_p25_n6_ok :
    graph5_1_p25_n6.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 25 6 = true := by decide

private def graph5_1_p5_n26 : Cover (CountObstruction 5) := .prune (0, 3, 2)
private theorem graph5_1_p5_n26_ok :
    graph5_1_p5_n26.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 5 26 = true := by decide

private def graph5_1_p21_n10 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (0, 2, 4))
    (.prune (2, 1, 0)))
  (.prune (0, 3, 2))
private theorem graph5_1_p21_n10_ok :
    graph5_1_p21_n10.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 21 10 = true := by decide

private def graph5_1_p13_n18 : Cover (CountObstruction 5) := .prune (0, 3, 2)
private theorem graph5_1_p13_n18_ok :
    graph5_1_p13_n18.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 13 18 = true := by decide

private def graph5_1_p29_n2 : Cover (CountObstruction 5) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 4, 2)))
  (.prune (0, 3, 2))
private theorem graph5_1_p29_n2_ok :
    graph5_1_p29_n2.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 29 2 = true := by decide

private def graph5_1_p3_n28 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (0, 2, 4))
    (.prune (2, 1, 0)))
private theorem graph5_1_p3_n28_ok :
    graph5_1_p3_n28.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 3 28 = true := by decide

private def graph5_1_p19_n12 : Cover (CountObstruction 5) := .prune (0, 2, 3)
private theorem graph5_1_p19_n12_ok :
    graph5_1_p19_n12.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 19 12 = true := by decide

private def graph5_1_p11_n20 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 4, 2)))
private theorem graph5_1_p11_n20_ok :
    graph5_1_p11_n20.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 11 20 = true := by decide

private def graph5_1_p27_n4 : Cover (CountObstruction 5) := .prune (0, 2, 3)
private theorem graph5_1_p27_n4_ok :
    graph5_1_p27_n4.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 27 4 = true := by decide

private def graph5_1_p7_n24 : Cover (CountObstruction 5) := .split 5
  (.prune (2, 0, 1))
  (.prune (0, 3, 2))
private theorem graph5_1_p7_n24_ok :
    graph5_1_p7_n24.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 7 24 = true := by decide

private def graph5_1_p23_n8 : Cover (CountObstruction 5) := .prune (0, 2, 4)
private theorem graph5_1_p23_n8_ok :
    graph5_1_p23_n8.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 23 8 = true := by decide

private def graph5_1_p15_n16 : Cover (CountObstruction 5) := .prune (2, 0, 1)
private theorem graph5_1_p15_n16_ok :
    graph5_1_p15_n16.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 15 16 = true := by decide

private def graph5_1_p31_n0 : Cover (CountObstruction 5) := .split 5
  (.prune (0, 2, 3))
  (.split 6
    (.prune (0, 2, 4))
    (.split 7
      (.split 8
        (.split 9
          (.full)
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.prune (2, 4, 2))))
      (.split 8
        (.split 9
          (.prune (2, 2, 4))
          (.prune (2, 3, 2)))
        (.split 9
          (.prune (2, 2, 3))
          (.full)))))
private theorem graph5_1_p31_n0_ok :
    graph5_1_p31_n0.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 31 0 = true := by decide

private def graph5_1_cover : Cover (CountObstruction 5) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph5_1_p0_n31) (graph5_1_p16_n15)) (.split 4 (graph5_1_p8_n23) (graph5_1_p24_n7))) (.split 3 (.split 4 (graph5_1_p4_n27) (graph5_1_p20_n11)) (.split 4 (graph5_1_p12_n19) (graph5_1_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph5_1_p2_n29) (graph5_1_p18_n13)) (.split 4 (graph5_1_p10_n21) (graph5_1_p26_n5))) (.split 3 (.split 4 (graph5_1_p6_n25) (graph5_1_p22_n9)) (.split 4 (graph5_1_p14_n17) (graph5_1_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph5_1_p1_n30) (graph5_1_p17_n14)) (.split 4 (graph5_1_p9_n22) (graph5_1_p25_n6))) (.split 3 (.split 4 (graph5_1_p5_n26) (graph5_1_p21_n10)) (.split 4 (graph5_1_p13_n18) (graph5_1_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph5_1_p3_n28) (graph5_1_p19_n12)) (.split 4 (graph5_1_p11_n20) (graph5_1_p27_n4))) (.split 3 (.split 4 (graph5_1_p7_n24) (graph5_1_p23_n8)) (.split 4 (graph5_1_p15_n16) (graph5_1_p31_n0)))))
private theorem graph5_1_cover_ok :
    graph5_1_cover.check 10 (verifyGraph 5 layout5_1) (countReject layout5_1.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph5_1_p0_n31_ok) (graph5_1_p16_n15_ok)) (Cover.check_split (graph5_1_p8_n23_ok) (graph5_1_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph5_1_p4_n27_ok) (graph5_1_p20_n11_ok)) (Cover.check_split (graph5_1_p12_n19_ok) (graph5_1_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph5_1_p2_n29_ok) (graph5_1_p18_n13_ok)) (Cover.check_split (graph5_1_p10_n21_ok) (graph5_1_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph5_1_p6_n25_ok) (graph5_1_p22_n9_ok)) (Cover.check_split (graph5_1_p14_n17_ok) (graph5_1_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph5_1_p1_n30_ok) (graph5_1_p17_n14_ok)) (Cover.check_split (graph5_1_p9_n22_ok) (graph5_1_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph5_1_p5_n26_ok) (graph5_1_p21_n10_ok)) (Cover.check_split (graph5_1_p13_n18_ok) (graph5_1_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph5_1_p3_n28_ok) (graph5_1_p19_n12_ok)) (Cover.check_split (graph5_1_p11_n20_ok) (graph5_1_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph5_1_p7_n24_ok) (graph5_1_p23_n8_ok)) (Cover.check_split (graph5_1_p15_n16_ok) (graph5_1_p31_n0_ok)))))
theorem graph5_1_check : ∀ x : Fin 1024, verifyGraph 5 layout5_1 x.val = true :=
  graph_coverage layout5_1 graph5_1_cover graph5_1_cover_ok

def layout6_0 : Layout 6 := ⟨32767, [(0, 0), (46359793379775246683308002939465, 656), (92719586759550493366616005878930, 1880), (139079380139325740049924008818395, 4060), (3986942230660671214764488252794002, 5905), (4033302024040446461447796255733467, 7100), (15762329749123583872324720999418148, 15870), (39174025405910083447395262483848045, 32767)], [
  (0, []),
  (656, []),
  (776, [(4, 5)]),
  (1104, [(3, 4)]),
  (1284, [(3, 5), (4, 3)]),
  (1880, []),
  (1940, [(3, 4)]),
  (2120, [(3, 4), (3, 5)]),
  (2180, [(3, 5)]),
  (2776, [(4, 5)]),
  (2956, [(3, 4), (3, 5)]),
  (3284, [(3, 5), (4, 3)]),
  (3404, [(3, 5)]),
  (4060, []),
  (4144, [(2, 4), (3, 2)]),
  (4354, [(2, 5), (3, 2), (4, 3)]),
  (4920, [(2, 3)]),
  (5010, [(2, 4), (3, 2)]),
  (5428, [(2, 3), (2, 4)]),
  (5458, [(2, 4)]),
  (5905, []),
  (6145, [(1, 5), (2, 1), (3, 2), (4, 3)]),
  (6264, [(1, 3), (2, 1)]),
  (6324, [(1, 3), (2, 1), (2, 4)]),
  (6354, [(1, 2)]),
  (6444, [(1, 2), (1, 3), (4, 5)]),
  (6474, [(1, 3), (2, 4), (2, 5)]),
  (6534, [(1, 3), (2, 4), (1, 5), (2, 1)]),
  (6801, [(1, 4), (2, 1)]),
  (6921, [(1, 4), (2, 3), (2, 1), (2, 5)]),
  (7100, []),
  (7130, [(2, 3), (4, 5)]),
  (7249, [(1, 4), (2, 1), (3, 2)]),
  (7429, [(1, 4), (2, 3), (2, 5)]),
  (7548, [(3, 4)]),
  (7638, [(2, 3), (2, 5), (4, 2)]),
  (8025, [(1, 3), (2, 1), (4, 5)]),
  (8085, [(1, 3), (2, 1), (2, 5), (4, 2)]),
  (8232, [(2, 4), (3, 2), (3, 5)]),
  (8322, [(2, 5), (3, 2)]),
  (8888, [(2, 3), (4, 5)]),
  (9098, [(2, 4), (3, 2), (3, 5)]),
  (9217, [(1, 5), (2, 1), (3, 2)]),
  (9336, [(1, 3), (2, 1), (4, 5)]),
  (9396, [(1, 2), (1, 3)]),
  (9426, [(1, 3), (2, 4)]),
  (9516, [(1, 3), (2, 1), (2, 4), (2, 5)]),
  (9546, [(1, 2), (4, 5)]),
  (9606, [(1, 3), (2, 4), (1, 5)]),
  (9873, [(1, 4), (2, 3), (2, 1)]),
  (9993, [(1, 4), (2, 1), (2, 5)]),
  (10172, [(4, 5)]),
  (10202, [(2, 3)]),
  (10412, [(2, 3), (2, 4), (2, 5)]),
  (10442, [(2, 4), (2, 5)]),
  (10889, [(4, 5)]),
  (11337, [(1, 4), (2, 1), (3, 2), (3, 5)]),
  (11397, [(1, 4), (2, 3), (2, 5), (1, 2)]),
  (11516, [(3, 4), (3, 5)]),
  (11726, [(2, 3), (2, 5)]),
  (11993, [(1, 3), (2, 1)]),
  (12173, [(1, 3), (2, 1), (2, 5)]),
  (12466, [(2, 5), (3, 2), (4, 3)]),
  (12586, [(2, 5), (3, 2)]),
  (13242, [(2, 3)]),
  (13361, [(1, 4), (3, 1)]),
  (13571, [(1, 4), (2, 5)]),
  (13690, [(2, 4), (3, 2)]),
  (13750, [(2, 5), (4, 2)]),
  (14137, [(1, 3), (4, 5)]),
  (14227, [(1, 3), (2, 5), (4, 2)]),
  (14377, [(1, 4), (3, 1), (3, 5)]),
  (14467, [(1, 4), (2, 5), (1, 2)]),
  (14586, [(2, 4), (3, 2), (3, 5)]),
  (14766, [(2, 5)]),
  (15033, [(1, 3)]),
  (15243, [(1, 3), (2, 5)]),
  (15481, [(1, 3), (2, 1)]),
  (15541, [(1, 5), (2, 1), (4, 2)]),
  (15571, [(1, 5), (2, 3), (2, 1), (4, 2)]),
  (15661, [(1, 5), (2, 1)]),
  (15691, [(1, 5), (2, 3), (2, 1)]),
  (15751, [(1, 3), (2, 4), (1, 5), (2, 1)]),
  (15870, []),
  (16317, [(1, 2)]),
  (16347, [(1, 2), (1, 3)]),
  (16420, [(2, 4), (3, 5)]),
  (16450, [(2, 5), (3, 4), (3, 2)]),
  (16897, [(1, 5), (2, 1), (3, 4), (3, 2)]),
  (17016, [(1, 2), (1, 3), (1, 4)]),
  (17076, [(1, 3), (2, 1), (2, 5), (4, 2)]),
  (17106, [(1, 3), (2, 4), (1, 2)]),
  (17196, [(1, 3), (2, 1), (2, 5)]),
  (17226, [(1, 3), (2, 4), (1, 2), (1, 5)]),
  (17286, [(1, 2), (3, 5), (4, 3)]),
  (17524, [(2, 3), (2, 5), (4, 2)]),
  (17734, [(2, 4), (3, 5)]),
  (18001, [(1, 4), (2, 3)]),
  (18181, [(1, 4), (2, 1), (3, 5), (2, 3)]),
  (18300, [(3, 5), (4, 3)]),
  (18390, [(2, 3), (2, 4)]),
  (18540, [(2, 3), (2, 5)]),
  (18630, [(2, 4), (3, 5), (2, 3)]),
  (19017, [(1, 4), (2, 3), (1, 5)]),
  (19077, [(1, 4), (2, 1), (3, 5)]),
  (19196, [(3, 5)]),
  (19406, [(2, 3), (2, 4), (2, 5)]),
  (19525, [(3, 5), (4, 3)]),
  (20181, [(1, 3), (2, 1), (2, 4)]),
  (20301, [(1, 3), (2, 1), (2, 4), (2, 5)]),
  (20594, [(2, 5), (4, 2)]),
  (20774, [(2, 5), (3, 4), (3, 2)]),
  (21041, [(1, 4)]),
  (21251, [(1, 4), (2, 5), (3, 1)]),
  (21370, [(2, 5), (3, 2), (4, 3)]),
  (21430, [(2, 4)]),
  (21878, [(2, 3), (2, 4)]),
  (22325, [(1, 3), (1, 5), (4, 1)]),
  (22355, [(1, 3), (2, 5), (1, 2), (4, 1)]),
  (22565, [(1, 4), (3, 5)]),
  (22595, [(1, 4), (2, 5), (3, 2), (1, 3)]),
  (22774, [(2, 4), (3, 5)]),
  (22894, [(2, 5), (3, 4)]),
  (23161, [(1, 5), (2, 1), (3, 2), (4, 3)]),
  (23221, [(1, 3), (2, 1), (2, 4)]),
  (23251, [(1, 5), (2, 3), (4, 1)]),
  (23341, [(1, 5), (2, 1), (3, 4)]),
  (23371, [(1, 3), (2, 4), (2, 5)]),
  (23431, [(1, 5), (2, 3), (2, 4), (2, 1)]),
  (23550, [(3, 4)]),
  (23669, [(1, 3), (1, 4)]),
  (23879, [(1, 3), (2, 5), (1, 4)]),
  (24445, [(1, 2), (3, 4)]),
  (24535, [(1, 2), (1, 3), (1, 4)]),
  (24682, [(2, 5)]),
  (24742, [(2, 5), (3, 4)]),
  (25129, [(1, 4), (1, 5)]),
  (25219, [(1, 4), (2, 5), (3, 1), (3, 2)]),
  (25338, [(2, 5), (3, 2)]),
  (25518, [(2, 4), (2, 5)]),
  (25637, [(1, 4), (3, 5), (1, 3)]),
  (25667, [(1, 4), (2, 5), (3, 2)]),
  (25846, [(2, 5), (3, 4), (3, 2)]),
  (25966, [(2, 4), (3, 5), (2, 3)]),
  (26233, [(1, 5), (2, 1), (3, 2)]),
  (26293, [(1, 5), (2, 1), (3, 4), (3, 2)]),
  (26323, [(1, 3), (2, 4)]),
  (26413, [(1, 3), (2, 1), (2, 4), (2, 5)]),
  (26443, [(1, 5), (2, 3)]),
  (26503, [(1, 5), (2, 3), (2, 4)]),
  (26622, [(3, 4), (3, 5)]),
  (26862, [(2, 3), (2, 4), (2, 5)]),
  (27309, [(1, 3), (1, 5)]),
  (27339, [(1, 3), (2, 5), (1, 2)]),
  (27757, [(1, 3), (1, 4), (1, 5)]),
  (27847, [(1, 3), (2, 5), (1, 4), (1, 2)]),
  (28413, [(1, 2), (3, 4), (3, 5)]),
  (28623, [(1, 2), (1, 3), (1, 4), (1, 5)]),
  (28707, [(2, 5), (3, 2), (4, 3)]),
  (29363, [(1, 3), (2, 4)]),
  (29483, [(1, 3), (2, 4), (2, 5)]),
  (29811, [(1, 3), (2, 4), (1, 2)]),
  (29991, [(1, 3), (2, 4), (1, 5), (2, 1)]),
  (30587, [(1, 2), (1, 4), (3, 1)]),
  (30647, [(1, 2), (1, 4)]),
  (30827, [(1, 3), (2, 4), (1, 2), (1, 5)]),
  (30887, [(1, 3), (2, 4), (1, 5)]),
  (31483, [(1, 2), (1, 4), (3, 1), (3, 5)]),
  (31663, [(1, 2), (1, 4), (1, 5)]),
  (31991, [(1, 2), (1, 4), (3, 5)]),
  (32111, [(1, 2), (1, 4), (3, 5), (1, 3)]),
  (32767, [])
]⟩

def layout6_1 : Layout 6 := ⟨32257, [(0, 0), (10538463329094206025, 6144), (21076926658188412050, 15360), (724197686894510579434433617920, 120), (724197686905049042763527823945, 6264), (724197686915587506092622029970, 15480), (1448395373789021158868867235840, 510), (45635595693534282960482473082880, 1), (45635595693544821423811567288905, 6145), (45635595693555359887140661494930, 15361), (46359793380428793539916906700800, 121), (46359793380439332003246000906825, 6265), (46359793380449870466575095112850, 15481), (3894946841588025770440635774739017, 6354), (3894946841588036308903964868945042, 15540), (3940582437281560053401118247821897, 6355), (3940582437281570591864447342027922, 15541), (7788445287802273058185731776448219, 32256), (7789893683176041002417942455272009, 6654), (7834080883495807341146214249531099, 32257), (7835529278869564746915095834148864, 511), (11683392129390288290163038456981211, 32376), (11729027725083822573123520930064091, 32377), (15578338970978292983677016043308178, 15870), (15623974566671816728174169422185033, 6655), (23412419854474068709433243010221202, 15871), (31155229546582786407731834125174491, 32766), (38989310430078562133488061092087515, 32767)], [
  (0, []),
  (1, []),
  (120, []),
  (121, []),
  (180, [(3, 4)]),
  (181, [(3, 4)]),
  (210, [(2, 4), (3, 2)]),
  (211, [(2, 4), (3, 2)]),
  (300, [(3, 4), (3, 5)]),
  (301, [(3, 4), (3, 5)]),
  (330, [(2, 4), (3, 2), (3, 5)]),
  (331, [(2, 4), (3, 2), (3, 5)]),
  (390, [(2, 4), (3, 5)]),
  (391, [(2, 4), (3, 5)]),
  (510, []),
  (511, []),
  (6144, []),
  (6145, []),
  (6264, []),
  (6265, []),
  (6324, [(3, 4)]),
  (6325, [(3, 4)]),
  (6354, []),
  (6355, []),
  (6444, [(2, 3), (4, 5)]),
  (6445, [(2, 3), (4, 5)]),
  (6474, [(2, 4), (3, 2), (3, 5)]),
  (6475, [(2, 4), (3, 2), (3, 5)]),
  (6534, [(2, 4), (3, 5)]),
  (6535, [(2, 4), (3, 5)]),
  (6654, []),
  (6655, []),
  (9216, [(4, 5)]),
  (9217, [(4, 5)]),
  (9336, [(4, 5)]),
  (9337, [(4, 5)]),
  (9396, [(2, 3)]),
  (9397, [(2, 3)]),
  (9426, [(2, 4), (3, 2)]),
  (9427, [(2, 4), (3, 2)]),
  (9516, [(3, 4), (3, 5)]),
  (9517, [(3, 4), (3, 5)]),
  (9546, [(4, 5)]),
  (9547, [(4, 5)]),
  (9606, [(2, 4), (3, 5), (2, 3)]),
  (9607, [(2, 4), (3, 5), (2, 3)]),
  (9726, [(4, 5)]),
  (9727, [(4, 5)]),
  (15360, []),
  (15361, []),
  (15480, []),
  (15481, []),
  (15540, []),
  (15541, []),
  (15570, [(2, 3)]),
  (15571, [(2, 3)]),
  (15660, [(4, 5)]),
  (15661, [(4, 5)]),
  (15690, [(2, 3), (4, 5)]),
  (15691, [(2, 3), (4, 5)]),
  (15750, [(2, 4), (3, 5)]),
  (15751, [(2, 4), (3, 5)]),
  (15870, []),
  (15871, []),
  (16896, [(3, 5), (4, 3)]),
  (16897, [(3, 5), (4, 3)]),
  (17016, [(2, 3), (2, 4)]),
  (17017, [(2, 3), (2, 4)]),
  (17076, [(3, 5), (4, 3)]),
  (17077, [(3, 5), (4, 3)]),
  (17106, [(2, 4)]),
  (17107, [(2, 4)]),
  (17196, [(3, 5)]),
  (17197, [(3, 5)]),
  (17226, [(2, 4), (2, 5)]),
  (17227, [(2, 4), (2, 5)]),
  (17286, [(3, 5), (4, 3)]),
  (17287, [(3, 5), (4, 3)]),
  (17406, [(3, 5), (4, 3)]),
  (17407, [(3, 5), (4, 3)]),
  (23040, [(3, 4)]),
  (23041, [(3, 4)]),
  (23160, [(3, 4)]),
  (23161, [(3, 4)]),
  (23220, [(3, 4)]),
  (23221, [(3, 4)]),
  (23250, [(2, 3), (2, 4)]),
  (23251, [(2, 3), (2, 4)]),
  (23340, [(3, 5), (4, 3)]),
  (23341, [(3, 5), (4, 3)]),
  (23370, [(2, 4), (3, 2), (3, 5)]),
  (23371, [(2, 4), (3, 2), (3, 5)]),
  (23430, [(2, 3), (2, 5), (4, 2)]),
  (23431, [(2, 3), (2, 5), (4, 2)]),
  (23550, [(3, 4)]),
  (23551, [(3, 4)]),
  (26112, [(3, 4), (3, 5)]),
  (26113, [(3, 4), (3, 5)]),
  (26232, [(3, 4), (3, 5)]),
  (26233, [(3, 4), (3, 5)]),
  (26292, [(3, 5)]),
  (26293, [(3, 5)]),
  (26322, [(2, 4), (3, 2)]),
  (26323, [(2, 4), (3, 2)]),
  (26412, [(3, 4), (3, 5)]),
  (26413, [(3, 4), (3, 5)]),
  (26442, [(2, 3), (2, 4), (2, 5)]),
  (26443, [(2, 3), (2, 4), (2, 5)]),
  (26502, [(2, 3), (2, 5)]),
  (26503, [(2, 3), (2, 5)]),
  (26622, [(3, 4), (3, 5)]),
  (26623, [(3, 4), (3, 5)]),
  (32256, []),
  (32257, []),
  (32376, []),
  (32377, []),
  (32436, [(3, 4)]),
  (32437, [(3, 4)]),
  (32466, [(2, 4), (3, 2)]),
  (32467, [(2, 4), (3, 2)]),
  (32556, [(3, 4), (3, 5)]),
  (32557, [(3, 4), (3, 5)]),
  (32586, [(2, 4), (3, 2), (3, 5)]),
  (32587, [(2, 4), (3, 2), (3, 5)]),
  (32646, [(2, 4), (3, 5)]),
  (32647, [(2, 4), (3, 5)]),
  (32766, []),
  (32767, [])
]⟩

def layout6_2 : Layout 6 := ⟨28707, [(0, 0), (90369967601903629111889269248, 656), (180739935203807258223778538496, 1880), (271109902805710887335667807744, 4060), (1947111321950560360708969205334162, 28672), (1947201691918162264338081094603410, 29328), (2039650168774907046797295268921344, 35), (2039740538742508950426407158190592, 691), (3986761490725467407506264474255506, 28707), (3986851860693069311135376363524754, 29363), (7788626027737445250064001354245266, 30552), (7881164874561791936152327417832448, 1915), (15669610162364033378958104993539218, 30587), (19471384329408409317886729984259730, 32732), (19563923176232756003975056047846912, 4095), (39035036395738359610974450364298898, 32767)], [
  (0, []),
  (35, []),
  (656, []),
  (691, []),
  (776, [(4, 5)]),
  (811, [(4, 5)]),
  (1104, [(3, 4)]),
  (1139, [(3, 4)]),
  (1284, [(3, 5), (4, 3)]),
  (1319, [(3, 5), (4, 3)]),
  (1880, []),
  (1915, []),
  (1940, [(3, 4)]),
  (1975, [(3, 4)]),
  (2120, [(3, 4), (3, 5)]),
  (2155, [(3, 4), (3, 5)]),
  (2180, [(3, 5)]),
  (2215, [(3, 5)]),
  (2776, [(4, 5)]),
  (2811, [(4, 5)]),
  (2956, [(3, 4), (3, 5)]),
  (2991, [(3, 4), (3, 5)]),
  (3284, [(3, 5), (4, 3)]),
  (3319, [(3, 5), (4, 3)]),
  (3404, [(3, 5)]),
  (3439, [(3, 5)]),
  (4060, []),
  (4095, []),
  (28672, []),
  (28707, []),
  (29328, []),
  (29363, []),
  (29448, [(4, 5)]),
  (29483, [(4, 5)]),
  (29776, [(3, 4)]),
  (29811, [(3, 4)]),
  (29956, [(3, 5), (4, 3)]),
  (29991, [(3, 5), (4, 3)]),
  (30552, []),
  (30587, []),
  (30612, [(3, 4)]),
  (30647, [(3, 4)]),
  (30792, [(3, 4), (3, 5)]),
  (30827, [(3, 4), (3, 5)]),
  (30852, [(3, 5)]),
  (30887, [(3, 5)]),
  (31448, [(4, 5)]),
  (31483, [(4, 5)]),
  (31628, [(3, 4), (3, 5)]),
  (31663, [(3, 4), (3, 5)]),
  (31956, [(3, 5), (4, 3)]),
  (31991, [(3, 5), (4, 3)]),
  (32076, [(3, 5)]),
  (32111, [(3, 5)]),
  (32732, []),
  (32767, [])
]⟩

def layout6_3 : Layout 6 := ⟨16897, [(0, 0), (2359305, 16384), (162130205211624000, 6144), (162130205213983305, 22528), (324260410423248000, 15360), (10376333123880222720, 512), (10376333123882582025, 16896), (10538463329091846720, 6656), (10538463329094206025, 23040), (11141502854866768310562754560, 144), (11141502854866768310565113865, 16528), (11141502855028898515774378560, 6288), (11141502855028898515776737865, 22672), (11141502855191028720986002560, 15504), (11141502865243101434442977280, 656), (11141502865243101434445336585, 17040), (11141502865405231639654601280, 6800), (11141502865405231639656960585, 23184), (22283005709733536621125509120, 408), (22283005709895666826337133120, 6552), (22283005710057797031548757120, 15768), (22283005720109869745005731840, 920), (22283005720271999950217355840, 7064), (713056183375558491185872896000, 36), (713056183375558491185875255305, 16420), (713056183375720621391084520000, 6180), (713056183375720621391086879305, 22564), (713056183375882751596296144000, 15396), (713056183385934824309753118720, 548), (713056183385934824309755478025, 16932), (713056183386096954514964742720, 6692), (713056183386096954514967102025, 23076), (724197686230425259496435650560, 180), (724197686230425259496438009865, 16564), (724197686230587389701647274560, 6324), (724197686230587389701649633865, 22708), (724197686240801592620315873280, 692), (724197686240801592620318232585, 17076), (724197686240963722825527497280, 6836), (724197686240963722825529856585, 23220), (735339189085292027806998405120, 444), (735339189095668360930878627840, 956), (1426112366751116982371745792000, 102), (1426112366751116982371748151305, 16486), (1426112366751279112576957416000, 6246), (1426112366751279112576959775305, 22630), (1426112366751441242782169040000, 15462), (1437253869605983750682308546560, 246), (1437253869605983750682310905865, 16630), (1448395372460850518992871301120, 510), (45635595693534282960482473082880, 1), (45635595693534282960482475442185, 16385), (45635595693534445090687684706880, 6145), (45635595693534445090687687066185, 22529), (45635595693534607220892896330880, 15361), (45635595693544659293606353305600, 513), (45635595693544659293606355664905, 16897), (45635595693544821423811564929600, 6657), (45635595693544821423811567288905, 23041), (45646737196389149728793035837440, 145), (45646737196389149728793038196745, 16529), (45646737196389311858998247461440, 6289), (45646737196389311858998249820745, 22673), (45646737196389473989203459085440, 15505), (45646737196399526061916916060160, 657), (45646737196399526061916918419465, 17041), (45646737196399688192122127684160, 6801), (45646737196399688192122130043465, 23185), (46348651876909841451668345978880, 37), (46348651876909841451668348338185, 16421), (46348651876910003581873557602880, 6181), (46348651876910003581873559962185, 22565), (46348651876910165712078769226880, 15397), (46348651876920217784792226201600, 549), (46348651876920217784792228560905, 16933), (46348651876920379914997437825600, 6693), (46348651876920379914997440184905, 23077), (46359793379764708219978908733440, 181), (46359793379764708219978911092745, 16565), (46359793379764870350184120357440, 6325), (46359793379764870350184122716745, 22709), (46359793379775084553102788956160, 693), (46359793379775084553102791315465, 17077), (46359793379775246683308000580160, 6837), (46359793379775246683308002939465, 23221), (3894222643901121045658282672522377, 31744), (3894222643901131421991406550385792, 15872), (3894233785403975912426593235276937, 31888), (3894233785403986288759717113140352, 16016), (3894244926906830454934493374783497, 16792), (3894244926906830617064698586407497, 22936), (3894244926906840831267617255006217, 17304), (3894244926906840993397822466630217, 23448), (3894244926906841155528027675894912, 16280), (3894935700084496604149468545418377, 31780), (3894935700084506980482592423281792, 15908), (3894946841587351308787573894189632, 6354), (3894946841587351308787573896548937, 22738), (3894946841587351470917779105813632, 15540), (3894946841587361685120697774412352, 6866), (3894946841587361685120697776771657, 23250), (3894957983090206013425679247679497, 16828), (3894957983090206175555884456944192, 6588), (3894957983090216389758803127902217, 17340), (3894957983090216551889008337166912, 7100), (3895648756267872162640654418314377, 31846), (3895648756267882214713367872929792, 614), (3895648756267882214713367875289097, 16998), (3895648756267882376843573084553792, 6758), (3895648756267882376843573086913097, 23142), (3895659897770726867278759767085632, 6390), (3895659897770726867278759769444937, 22774), (3895659897770737081481678435684352, 758), (3895659897770737081481678438043657, 17142), (3895671039273581571916865120575497, 16894), (3895671039273591948249988998438912, 1022), (3939858239594655328618765145605257, 31745), (3939858239594665704951889023468672, 15873), (3939869381097510195387075708359817, 31889), (3939869381097520571720199586223232, 16017), (3939880522600364737894975845507072, 409), (3939880522600364900025181057131072, 6553), (3939880522600365062155386268755072, 15769), (3939880522600375114228099725729792, 921), (3939880522600375276358304937353792, 7065), (3940571295778030887109951018501257, 31781), (3940571295778041263443074896364672, 15909), (3940582437280885591748056367272512, 6355), (3940582437280885591748056369631817, 22739), (3940582437280885753878261578896512, 15541), (3940582437280895968081180247495232, 6867), (3940582437280895968081180249854537, 23251), (3940593578783740296386161718403072, 445), (3940593578783750672719285598625792, 957), (3941284351961406121340726465789952, 103), (3941284351961406121340726468149257, 16487), (3941284351961406283470931677413952, 6247), (3941284351961406283470931679773257, 22631), (3941284351961406445601136889037952, 15463), (3941295493464260988109037028544512, 247), (3941295493464260988109037030903817, 16631), (7788445287802252143389278799660169, 32256), (7788456429305107010157589362414729, 32400), (7788467570807951500592776044946569, 32152), (7789158343985627701880464672556169, 32292), (7789169485488472192315651355088009, 31924), (7789169485488482568648775232951424, 16052), (7789180626991326896953756706218569, 22972), (7789180626991327059083961915483264, 15804), (7789180626991337273286880586441289, 23484), (7789871400169003260371650543092864, 15974), (7789882541671847750806837225624704, 15606), (7789882541671857965009755894223424, 6902), (7789882541671857965009755896582729, 23286), (7789893683174702455444942576755264, 6654), (7789893683174712669647861247713289, 17406), (7834080883495786426349761272743049, 32257), (7834092024998641293118071835497609, 32401), (7834103166501485459292848094781449, 16793), (7834103166501485621423053306405449, 22937), (7834103166501495835625971975004169, 17305), (7834103166501495997756177186628169, 23449), (7834103166501496159886382395892864, 16281), (7834793939679161984840947145639049, 32293), (7834805081182006475276133828170889, 31925), (7834805081182016851609257706034304, 16053), (7834816222684861017784033967677449, 16829), (7834816222684861179914239176942144, 6589), (7834816222684871394117157847900169, 17341), (7834816222684871556247363057164864, 7101), (7835506995862527166999009138312329, 31847), (7835506995862537219071722592927744, 615), (7835506995862537219071722595287049, 16999), (7835506995862537381201927804551744, 6759), (7835506995862537381201927806911049, 23143), (7835518137365381871637114487083584, 6391), (7835518137365381871637114489442889, 22775), (7835518137365392085840033155682304, 759), (7835518137365392085840033158041609, 17143), (7835529278868236576275219838214144, 511), (11682690214709082598323772172084361, 32664), (11683392129389603290046647482225801, 32436), (11683403270892458156814958042621056, 16316), (11684094044070123981769522792367241, 32358), (11684105185572968472204709474899081, 31990), (11684116327075823176842814826029641, 23038), (11684116327075833553175938703893056, 7166), (11728325810402606504951130764944521, 32153), (11729027725083137573007129955308681, 32437), (11729038866585981901312111426216521, 22973), (11729038866585982063442316635481216, 15805), (11729038866585992277645235306439241, 23485), (11729729639763658264730005263090816, 15975), (11729740781266502755165191945622656, 15607), (11729740781266512969368110614221376, 6903), (11729740781266512969368110616580681, 23287), (11729751922769357297673092087488521, 16895), (11729751922769367674006215965351936, 1023), (15577625914793568501879706411672713, 32188), (15578327829474099569935705599677568, 16118), (15578338970976944060370892282209408, 15870), (15578338970976954274573810953167433, 23550), (15622548454303737602682126892082313, 32665), (15623261510487113161173312762619008, 16317), (15623952283664778986127877512365193, 32359), (15623963425167623476563064194897033, 31991), (15623974566670478181201169543668288, 6655), (15623974566670488395404088214626313, 17407), (19471848558694699599610702538810505, 32700), (19472550473375220291333577848951945, 32502), (19517484154388223506238061131670665, 32189), (19518186069068754574294060319675520, 16119), (19518197210571598902599041792942665, 23039), (19518197210571609278932165670806080, 7167), (23366784258779185503166636778398857, 32254), (23366784258779195879499760656262272, 16382), (23411706798289354603969057258808457, 32701), (23412408712969875295691932568949897, 32503), (23412419854472719786127119249122432, 15871), (23412419854472730000330037920080457, 23551), (31155229546581437322295505152451721, 32766), (31200865142274961228922863745311881, 32255), (31200865142274971605255987623175296, 16383), (38989310430077213048051732119364745, 32767)], [
  (0, []),
  (1, []),
  (36, []),
  (37, []),
  (66, [(2, 3)]),
  (67, [(2, 3)]),
  (102, []),
  (103, []),
  (144, []),
  (145, []),
  (180, []),
  (181, []),
  (210, [(2, 3)]),
  (211, [(2, 3)]),
  (246, []),
  (247, []),
  (264, [(4, 5)]),
  (265, [(4, 5)]),
  (300, [(4, 5)]),
  (301, [(4, 5)]),
  (330, [(2, 3), (4, 5)]),
  (331, [(2, 3), (4, 5)]),
  (366, [(4, 5)]),
  (367, [(4, 5)]),
  (408, []),
  (409, []),
  (444, []),
  (445, []),
  (474, [(2, 3)]),
  (475, [(2, 3)]),
  (510, []),
  (511, []),
  (512, []),
  (513, []),
  (548, []),
  (549, []),
  (578, [(2, 3)]),
  (579, [(2, 3)]),
  (614, []),
  (615, []),
  (656, []),
  (657, []),
  (692, []),
  (693, []),
  (722, [(2, 3)]),
  (723, [(2, 3)]),
  (758, []),
  (759, []),
  (776, [(4, 5)]),
  (777, [(4, 5)]),
  (812, [(4, 5)]),
  (813, [(4, 5)]),
  (842, [(2, 3), (4, 5)]),
  (843, [(2, 3), (4, 5)]),
  (878, [(4, 5)]),
  (879, [(4, 5)]),
  (920, []),
  (921, []),
  (956, []),
  (957, []),
  (986, [(2, 3)]),
  (987, [(2, 3)]),
  (1022, []),
  (1023, []),
  (6144, []),
  (6145, []),
  (6180, []),
  (6181, []),
  (6210, [(2, 3), (4, 5)]),
  (6211, [(2, 3), (4, 5)]),
  (6246, []),
  (6247, []),
  (6288, []),
  (6289, []),
  (6324, []),
  (6325, []),
  (6354, []),
  (6355, []),
  (6390, []),
  (6391, []),
  (6408, [(2, 3), (4, 5)]),
  (6409, [(2, 3), (4, 5)]),
  (6444, [(2, 3), (4, 5)]),
  (6445, [(2, 3), (4, 5)]),
  (6474, [(2, 3), (4, 5)]),
  (6475, [(2, 3), (4, 5)]),
  (6510, [(2, 3), (4, 5)]),
  (6511, [(2, 3), (4, 5)]),
  (6552, []),
  (6553, []),
  (6588, []),
  (6589, []),
  (6618, [(2, 3), (4, 5)]),
  (6619, [(2, 3), (4, 5)]),
  (6654, []),
  (6655, []),
  (6656, []),
  (6657, []),
  (6692, []),
  (6693, []),
  (6722, [(2, 3), (4, 5)]),
  (6723, [(2, 3), (4, 5)]),
  (6758, []),
  (6759, []),
  (6800, []),
  (6801, []),
  (6836, []),
  (6837, []),
  (6866, []),
  (6867, []),
  (6902, []),
  (6903, []),
  (6920, [(2, 3), (4, 5)]),
  (6921, [(2, 3), (4, 5)]),
  (6956, [(2, 3), (4, 5)]),
  (6957, [(2, 3), (4, 5)]),
  (6986, [(2, 3), (4, 5)]),
  (6987, [(2, 3), (4, 5)]),
  (7022, [(2, 3), (4, 5)]),
  (7023, [(2, 3), (4, 5)]),
  (7064, []),
  (7065, []),
  (7100, []),
  (7101, []),
  (7130, [(2, 3), (4, 5)]),
  (7131, [(2, 3), (4, 5)]),
  (7166, []),
  (7167, []),
  (9216, [(4, 5)]),
  (9217, [(4, 5)]),
  (9252, [(4, 5)]),
  (9253, [(4, 5)]),
  (9282, [(2, 3)]),
  (9283, [(2, 3)]),
  (9318, [(4, 5)]),
  (9319, [(4, 5)]),
  (9360, [(2, 3)]),
  (9361, [(2, 3)]),
  (9396, [(2, 3)]),
  (9397, [(2, 3)]),
  (9426, [(2, 3)]),
  (9427, [(2, 3)]),
  (9462, [(2, 3)]),
  (9463, [(2, 3)]),
  (9480, [(4, 5)]),
  (9481, [(4, 5)]),
  (9516, [(4, 5)]),
  (9517, [(4, 5)]),
  (9546, [(4, 5)]),
  (9547, [(4, 5)]),
  (9582, [(4, 5)]),
  (9583, [(4, 5)]),
  (9624, [(4, 5)]),
  (9625, [(4, 5)]),
  (9660, [(4, 5)]),
  (9661, [(4, 5)]),
  (9690, [(2, 3)]),
  (9691, [(2, 3)]),
  (9726, [(4, 5)]),
  (9727, [(4, 5)]),
  (9728, [(4, 5)]),
  (9729, [(4, 5)]),
  (9764, [(4, 5)]),
  (9765, [(4, 5)]),
  (9794, [(2, 3)]),
  (9795, [(2, 3)]),
  (9830, [(4, 5)]),
  (9831, [(4, 5)]),
  (9872, [(2, 3)]),
  (9873, [(2, 3)]),
  (9908, [(2, 3)]),
  (9909, [(2, 3)]),
  (9938, [(2, 3)]),
  (9939, [(2, 3)]),
  (9974, [(2, 3)]),
  (9975, [(2, 3)]),
  (9992, [(4, 5)]),
  (9993, [(4, 5)]),
  (10028, [(4, 5)]),
  (10029, [(4, 5)]),
  (10058, [(4, 5)]),
  (10059, [(4, 5)]),
  (10094, [(4, 5)]),
  (10095, [(4, 5)]),
  (10136, [(4, 5)]),
  (10137, [(4, 5)]),
  (10172, [(4, 5)]),
  (10173, [(4, 5)]),
  (10202, [(2, 3)]),
  (10203, [(2, 3)]),
  (10238, [(4, 5)]),
  (10239, [(4, 5)]),
  (15360, []),
  (15361, []),
  (15396, []),
  (15397, []),
  (15426, [(2, 3)]),
  (15427, [(2, 3)]),
  (15462, []),
  (15463, []),
  (15504, []),
  (15505, []),
  (15540, []),
  (15541, []),
  (15570, [(2, 3)]),
  (15571, [(2, 3)]),
  (15606, []),
  (15607, []),
  (15624, [(4, 5)]),
  (15625, [(4, 5)]),
  (15660, [(4, 5)]),
  (15661, [(4, 5)]),
  (15690, [(2, 3), (4, 5)]),
  (15691, [(2, 3), (4, 5)]),
  (15726, [(4, 5)]),
  (15727, [(4, 5)]),
  (15768, []),
  (15769, []),
  (15804, []),
  (15805, []),
  (15834, [(2, 3)]),
  (15835, [(2, 3)]),
  (15870, []),
  (15871, []),
  (15872, []),
  (15873, []),
  (15908, []),
  (15909, []),
  (15938, [(2, 3)]),
  (15939, [(2, 3)]),
  (15974, []),
  (15975, []),
  (16016, []),
  (16017, []),
  (16052, []),
  (16053, []),
  (16082, [(2, 3)]),
  (16083, [(2, 3)]),
  (16118, []),
  (16119, []),
  (16136, [(4, 5)]),
  (16137, [(4, 5)]),
  (16172, [(4, 5)]),
  (16173, [(4, 5)]),
  (16202, [(2, 3), (4, 5)]),
  (16203, [(2, 3), (4, 5)]),
  (16238, [(4, 5)]),
  (16239, [(4, 5)]),
  (16280, []),
  (16281, []),
  (16316, []),
  (16317, []),
  (16346, [(2, 3)]),
  (16347, [(2, 3)]),
  (16382, []),
  (16383, []),
  (16384, []),
  (16385, []),
  (16420, []),
  (16421, []),
  (16450, [(2, 3)]),
  (16451, [(2, 3)]),
  (16486, []),
  (16487, []),
  (16528, []),
  (16529, []),
  (16564, []),
  (16565, []),
  (16594, [(2, 3)]),
  (16595, [(2, 3)]),
  (16630, []),
  (16631, []),
  (16648, [(4, 5)]),
  (16649, [(4, 5)]),
  (16684, [(4, 5)]),
  (16685, [(4, 5)]),
  (16714, [(2, 3), (4, 5)]),
  (16715, [(2, 3), (4, 5)]),
  (16750, [(4, 5)]),
  (16751, [(4, 5)]),
  (16792, []),
  (16793, []),
  (16828, []),
  (16829, []),
  (16858, [(2, 3)]),
  (16859, [(2, 3)]),
  (16894, []),
  (16895, []),
  (16896, []),
  (16897, []),
  (16932, []),
  (16933, []),
  (16962, [(2, 3)]),
  (16963, [(2, 3)]),
  (16998, []),
  (16999, []),
  (17040, []),
  (17041, []),
  (17076, []),
  (17077, []),
  (17106, [(2, 3)]),
  (17107, [(2, 3)]),
  (17142, []),
  (17143, []),
  (17160, [(4, 5)]),
  (17161, [(4, 5)]),
  (17196, [(4, 5)]),
  (17197, [(4, 5)]),
  (17226, [(2, 3), (4, 5)]),
  (17227, [(2, 3), (4, 5)]),
  (17262, [(4, 5)]),
  (17263, [(4, 5)]),
  (17304, []),
  (17305, []),
  (17340, []),
  (17341, []),
  (17370, [(2, 3)]),
  (17371, [(2, 3)]),
  (17406, []),
  (17407, []),
  (22528, []),
  (22529, []),
  (22564, []),
  (22565, []),
  (22594, [(2, 3), (4, 5)]),
  (22595, [(2, 3), (4, 5)]),
  (22630, []),
  (22631, []),
  (22672, []),
  (22673, []),
  (22708, []),
  (22709, []),
  (22738, []),
  (22739, []),
  (22774, []),
  (22775, []),
  (22792, [(2, 3), (4, 5)]),
  (22793, [(2, 3), (4, 5)]),
  (22828, [(2, 3), (4, 5)]),
  (22829, [(2, 3), (4, 5)]),
  (22858, [(2, 3), (4, 5)]),
  (22859, [(2, 3), (4, 5)]),
  (22894, [(2, 3), (4, 5)]),
  (22895, [(2, 3), (4, 5)]),
  (22936, []),
  (22937, []),
  (22972, []),
  (22973, []),
  (23002, [(2, 3), (4, 5)]),
  (23003, [(2, 3), (4, 5)]),
  (23038, []),
  (23039, []),
  (23040, []),
  (23041, []),
  (23076, []),
  (23077, []),
  (23106, [(2, 3), (4, 5)]),
  (23107, [(2, 3), (4, 5)]),
  (23142, []),
  (23143, []),
  (23184, []),
  (23185, []),
  (23220, []),
  (23221, []),
  (23250, []),
  (23251, []),
  (23286, []),
  (23287, []),
  (23304, [(2, 3), (4, 5)]),
  (23305, [(2, 3), (4, 5)]),
  (23340, [(2, 3), (4, 5)]),
  (23341, [(2, 3), (4, 5)]),
  (23370, [(2, 3), (4, 5)]),
  (23371, [(2, 3), (4, 5)]),
  (23406, [(2, 3), (4, 5)]),
  (23407, [(2, 3), (4, 5)]),
  (23448, []),
  (23449, []),
  (23484, []),
  (23485, []),
  (23514, [(2, 3), (4, 5)]),
  (23515, [(2, 3), (4, 5)]),
  (23550, []),
  (23551, []),
  (25600, [(4, 5)]),
  (25601, [(4, 5)]),
  (25636, [(4, 5)]),
  (25637, [(4, 5)]),
  (25666, [(2, 3)]),
  (25667, [(2, 3)]),
  (25702, [(4, 5)]),
  (25703, [(4, 5)]),
  (25744, [(2, 3)]),
  (25745, [(2, 3)]),
  (25780, [(2, 3)]),
  (25781, [(2, 3)]),
  (25810, [(2, 3)]),
  (25811, [(2, 3)]),
  (25846, [(2, 3)]),
  (25847, [(2, 3)]),
  (25864, [(4, 5)]),
  (25865, [(4, 5)]),
  (25900, [(4, 5)]),
  (25901, [(4, 5)]),
  (25930, [(4, 5)]),
  (25931, [(4, 5)]),
  (25966, [(4, 5)]),
  (25967, [(4, 5)]),
  (26008, [(4, 5)]),
  (26009, [(4, 5)]),
  (26044, [(4, 5)]),
  (26045, [(4, 5)]),
  (26074, [(2, 3)]),
  (26075, [(2, 3)]),
  (26110, [(4, 5)]),
  (26111, [(4, 5)]),
  (26112, [(4, 5)]),
  (26113, [(4, 5)]),
  (26148, [(4, 5)]),
  (26149, [(4, 5)]),
  (26178, [(2, 3)]),
  (26179, [(2, 3)]),
  (26214, [(4, 5)]),
  (26215, [(4, 5)]),
  (26256, [(2, 3)]),
  (26257, [(2, 3)]),
  (26292, [(2, 3)]),
  (26293, [(2, 3)]),
  (26322, [(2, 3)]),
  (26323, [(2, 3)]),
  (26358, [(2, 3)]),
  (26359, [(2, 3)]),
  (26376, [(4, 5)]),
  (26377, [(4, 5)]),
  (26412, [(4, 5)]),
  (26413, [(4, 5)]),
  (26442, [(4, 5)]),
  (26443, [(4, 5)]),
  (26478, [(4, 5)]),
  (26479, [(4, 5)]),
  (26520, [(4, 5)]),
  (26521, [(4, 5)]),
  (26556, [(4, 5)]),
  (26557, [(4, 5)]),
  (26586, [(2, 3)]),
  (26587, [(2, 3)]),
  (26622, [(4, 5)]),
  (26623, [(4, 5)]),
  (31744, []),
  (31745, []),
  (31780, []),
  (31781, []),
  (31810, [(2, 3)]),
  (31811, [(2, 3)]),
  (31846, []),
  (31847, []),
  (31888, []),
  (31889, []),
  (31924, []),
  (31925, []),
  (31954, [(2, 3)]),
  (31955, [(2, 3)]),
  (31990, []),
  (31991, []),
  (32008, [(4, 5)]),
  (32009, [(4, 5)]),
  (32044, [(4, 5)]),
  (32045, [(4, 5)]),
  (32074, [(2, 3), (4, 5)]),
  (32075, [(2, 3), (4, 5)]),
  (32110, [(4, 5)]),
  (32111, [(4, 5)]),
  (32152, []),
  (32153, []),
  (32188, []),
  (32189, []),
  (32218, [(2, 3)]),
  (32219, [(2, 3)]),
  (32254, []),
  (32255, []),
  (32256, []),
  (32257, []),
  (32292, []),
  (32293, []),
  (32322, [(2, 3)]),
  (32323, [(2, 3)]),
  (32358, []),
  (32359, []),
  (32400, []),
  (32401, []),
  (32436, []),
  (32437, []),
  (32466, [(2, 3)]),
  (32467, [(2, 3)]),
  (32502, []),
  (32503, []),
  (32520, [(4, 5)]),
  (32521, [(4, 5)]),
  (32556, [(4, 5)]),
  (32557, [(4, 5)]),
  (32586, [(2, 3), (4, 5)]),
  (32587, [(2, 3), (4, 5)]),
  (32622, [(4, 5)]),
  (32623, [(4, 5)]),
  (32664, []),
  (32665, []),
  (32700, []),
  (32701, []),
  (32730, [(2, 3)]),
  (32731, [(2, 3)]),
  (32766, []),
  (32767, [])
]⟩

def layouts6 : List (Layout 6) := [layout6_0, layout6_1, layout6_2, layout6_3]

def normalizations6 : List (Normalization 6) := [
  (656, 3, [(1, 2), (1, 4), (3, 5), (1, 3)]),
  (776, 3, [(1, 2), (1, 4), (3, 5)]),
  (1104, 3, [(1, 2), (1, 4), (1, 5)]),
  (1284, 3, [(1, 2), (1, 4), (3, 1), (3, 5)]),
  (2120, 3, [(1, 2), (1, 4)]),
  (2180, 3, [(1, 2), (1, 4), (3, 1)]),
  (4144, 3, [(1, 2), (1, 3), (1, 4), (1, 5)]),
  (4354, 3, [(1, 2), (3, 4), (3, 5)]),
  (5872, 1, [(1, 2), (1, 3), (1, 4), (1, 5)]),
  (5902, 1, [(0, 2), (1, 0), (1, 3), (1, 4), (1, 5)]),
  (5905, 2, [(2, 3), (2, 4), (2, 5)]),
  (6145, 3, [(3, 4), (3, 5)]),
  (6349, 1, [(0, 2), (1, 3), (1, 4), (1, 5)]),
  (6354, 2, [(1, 3), (2, 1), (2, 4), (2, 5)]),
  (6444, 2, [(1, 3), (2, 4)]),
  (6451, 1, [(0, 2), (1, 3), (0, 4), (1, 0)]),
  (8232, 3, [(1, 2), (1, 3), (1, 4)]),
  (8322, 3, [(1, 2), (3, 4)]),
  (9217, 3, [(3, 4)]),
  (9387, 1, [(0, 2), (1, 3), (0, 4), (1, 0), (1, 5)]),
  (9396, 2, [(1, 3), (2, 4), (2, 5)]),
  (9546, 2, [(1, 3), (2, 1), (2, 4)]),
  (9557, 1, [(0, 2), (1, 3), (1, 4)]),
  (10889, 2, [(2, 3), (2, 4)]),
  (10902, 1, [(0, 2), (1, 0), (1, 3), (1, 4)]),
  (11112, 1, [(1, 2), (1, 3), (1, 4)]),
  (16420, 3, [(1, 2), (1, 3)]),
  (16450, 3, [(1, 2)]),
  (16897, 3, []),
  (16999, 1, [(0, 2), (1, 3), (0, 4), (1, 5)]),
  (17016, 2, [(1, 3), (2, 4), (1, 5), (2, 1)]),
  (17286, 2, [(1, 3), (2, 1)]),
  (17305, 1, [(0, 2), (1, 3)]),
  (19525, 2, [(2, 3)]),
  (19546, 1, [(0, 2), (1, 0), (1, 3)]),
  (19876, 1, [(1, 2), (1, 3)]),
  (28707, 2, []),
  (28732, 1, [(0, 2), (1, 0)]),
  (29122, 1, [(1, 2)]),
  (32257, 1, []),
  (32767, 0, [])
]

private def partition6_p0_n31 : Cover (PartitionObstruction 6) := .prune (.isolated 0)
private theorem partition6_p0_n31_ok :
    partition6_p0_n31.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 0 31 = true := by decide

private def partition6_p16_n15 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 4 2)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 4 3)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 4 2))))
        (.prune (.transitive 0 5 1))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 3 4)))
              (.prune (.transitive 0 5 2))))
          (.prune (.transitive 1 3 2)))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 4 2)))
          (.prune (.transitive 1 3 2)))
        (.prune (.transitive 0 5 1)))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3))))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 2 4)))
          (.prune (.transitive 1 2 3)))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 1 4))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 4 3)))
              (.prune (.transitive 0 5 2))))
          (.prune (.transitive 1 2 3)))
        (.prune (.transitive 0 5 1))))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 2 1 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 3 4)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 2 4))))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.prune (.transitive 2 1 3))
          (.split 10
            (.prune (.transitive 2 1 4))
            (.split 11
              (.split 12
                (.prune (.transitive 3 1 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3))))
              (.prune (.transitive 0 5 2)))))
        (.prune (.transitive 0 5 1)))))
private theorem partition6_p16_n15_ok :
    partition6_p16_n15.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 16 15 = true := by decide

private def partition6_p8_n23 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 1 5 2)))
            (.prune (.transitive 0 4 2)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 1 5 3)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 1 5 2)))
            (.prune (.transitive 0 4 2)))))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 1 3 5)))
                (.prune (.transitive 0 4 3))))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 3 2)))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 1 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 3 2))))
      (.prune (.transitive 0 4 1))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5))))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 1 2 5)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 2 3)))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 1 5))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 1 5 3)))
                (.prune (.transitive 0 4 3))))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 2 3))))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 2 1 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 1 3 5)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 1 2 5)))
            (.prune (.transitive 0 4 2))))
        (.split 9
          (.prune (.transitive 2 1 3))
          (.split 10
            (.split 11
              (.prune (.transitive 2 1 5))
              (.split 12
                (.split 13
                  (.prune (.transitive 3 1 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5))))
                (.prune (.transitive 0 4 3))))
            (.prune (.transitive 0 4 2)))))
      (.prune (.transitive 0 4 1))))
private theorem partition6_p8_n23_ok :
    partition6_p8_n23.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 8 23 = true := by decide

private def partition6_p24_n7 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 3 2)))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 1 2 3)))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 2 1 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 0 5))
                    (.full))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2))))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1))))
private theorem partition6_p24_n7_ok :
    partition6_p24_n7.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 24 7 = true := by decide

private def partition6_p4_n27 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 1 5 2)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 1 5 4)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 1 5 2))))
          (.prune (.transitive 0 3 2))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 1 4 5)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4))))
            (.prune (.transitive 1 4 2)))
          (.prune (.transitive 0 3 2)))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 1 5 2)))
            (.prune (.transitive 1 4 2)))
          (.prune (.transitive 0 3 2)))))
    (.prune (.transitive 0 3 1)))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.full))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 1 2 5)))
            (.prune (.transitive 1 2 4)))
          (.prune (.transitive 0 3 2)))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 1 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 1 5 4)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4))))
            (.prune (.transitive 1 2 4)))
          (.prune (.transitive 0 3 2))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 1 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 1 4 5)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 1 2 5))))
          (.prune (.transitive 0 3 2)))
        (.split 9
          (.split 10
            (.prune (.transitive 2 1 4))
            (.split 11
              (.prune (.transitive 2 1 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 1 5))
                    (.full))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))))
          (.prune (.transitive 0 3 2)))))
    (.prune (.transitive 0 3 1)))
private theorem partition6_p4_n27_ok :
    partition6_p4_n27.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 4 27 = true := by decide

private def partition6_p20_n11 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 4 2)))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 5 1))))
    (.prune (.transitive 0 3 1)))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 0 5 4))))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 1 2 4)))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 1 4))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4))))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 5 2))))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 5 1))))
    (.prune (.transitive 0 3 1)))
private theorem partition6_p20_n11_ok :
    partition6_p20_n11.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 20 11 = true := by decide

private def partition6_p12_n19 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 1 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2))))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 0 3 5))))
              (.prune (.transitive 1 2 5)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2)))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 1 5))
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 0 3 5)))))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2))))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
private theorem partition6_p12_n19_ok :
    partition6_p12_n19.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 12 19 = true := by decide

private def partition6_p28_n3 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.prune (.transitive 4 0 5))
                    (.full))))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
private theorem partition6_p28_n3_ok :
    partition6_p28_n3.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 28 3 = true := by decide

private def partition6_p2_n29 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 1 5 3)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 1 5 4)))
                  (.prune (.transitive 1 5 3))))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.split 14
                    (.full)
                    (.prune (.transitive 1 4 5))))
                (.prune (.transitive 1 4 3)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 1 5 3)))
                (.prune (.transitive 1 4 3)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.full))
                  (.prune (.transitive 1 3 5)))
                (.prune (.transitive 1 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.transitive 3 1 5))
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 1 5 4))))
                (.prune (.transitive 1 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (.transitive 3 1 4))
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 1 4 5)))
                  (.prune (.transitive 1 3 5))))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (.transitive 3 1 4))
                (.split 13
                  (.prune (.transitive 3 1 5))
                  (.split 14
                    (.prune (.transitive 4 1 5))
                    (.full))))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3))))))
  (.prune (.transitive 0 2 1))
private theorem partition6_p2_n29_ok :
    partition6_p2_n29.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 2 29 = true := by decide

private def partition6_p18_n13 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 4 3))))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 5 1))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 1 3 4))))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.prune (.transitive 3 1 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 5 1)))))
  (.prune (.transitive 0 2 1))
private theorem partition6_p18_n13_ok :
    partition6_p18_n13.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 18 13 = true := by decide

private def partition6_p10_n21 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 1 5 3)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 2 5))))
          (.prune (.transitive 0 2 3))))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 1 3 5)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 2 5))))
          (.prune (.transitive 0 2 3)))
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.transitive 3 1 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5))))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 2 5))))
          (.prune (.transitive 0 2 3))))
      (.prune (.transitive 0 4 1))))
  (.prune (.transitive 0 2 1))
private theorem partition6_p10_n21_ok :
    partition6_p10_n21.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 10 21 = true := by decide

private def partition6_p26_n5 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 0 5))
                    (.full))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 0 4 3)))))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1))))
  (.prune (.transitive 0 2 1))
private theorem partition6_p26_n5_ok :
    partition6_p26_n5.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 26 5 = true := by decide

private def partition6_p6_n25 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 1 5 4)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))))
      (.split 8
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 1 4 5)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4))))
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 1 5))
                    (.full))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4))))))
    (.prune (.transitive 0 3 1)))
  (.prune (.transitive 0 2 1))
private theorem partition6_p6_n25_ok :
    partition6_p6_n25.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 6 25 = true := by decide

private def partition6_p22_n9 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.split 8
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4))))
                (.prune (.transitive 0 3 4))))
            (.prune (.transitive 0 2 4))))
        (.prune (.transitive 0 5 1))))
    (.prune (.transitive 0 3 1)))
  (.prune (.transitive 0 2 1))
private theorem partition6_p22_n9_ok :
    partition6_p22_n9.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 22 9 = true := by decide

private def partition6_p14_n17 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 0 3 5))))
              (.prune (.transitive 0 2 5))))))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
  (.prune (.transitive 0 2 1))
private theorem partition6_p14_n17_ok :
    partition6_p14_n17.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 14 17 = true := by decide

private def partition6_p30_n1 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.isolated 1))
        (.prune (.transitive 0 5 1)))
      (.prune (.transitive 0 4 1)))
    (.prune (.transitive 0 3 1)))
  (.prune (.transitive 0 2 1))
private theorem partition6_p30_n1_ok :
    partition6_p30_n1.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 30 1 = true := by decide

private def partition6_p1_n30 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 2 5 3)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 2 5 4)))
                  (.prune (.transitive 2 5 3)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.split 14
                    (.full)
                    (.prune (.transitive 2 4 5))))
                (.prune (.transitive 2 4 3)))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 2 5 3)))
                (.prune (.transitive 2 4 3)))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.full))
                  (.prune (.transitive 2 3 5)))
                (.prune (.transitive 2 3 4)))
              (.split 12
                (.split 13
                  (.prune (.transitive 3 2 5))
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 2 5 4))))
                (.prune (.transitive 2 3 4))))
            (.split 11
              (.split 12
                (.prune (.transitive 3 2 4))
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 2 4 5)))
                  (.prune (.transitive 2 3 5))))
              (.split 12
                (.prune (.transitive 3 2 4))
                (.split 13
                  (.prune (.transitive 3 2 5))
                  (.split 14
                    (.prune (.transitive 4 2 5))
                    (.full)))))))
        (.prune (.transitive 0 1 5)))
      (.prune (.transitive 0 1 4)))
    (.prune (.transitive 0 1 3)))
  (.prune (.transitive 0 1 2))
private theorem partition6_p1_n30_ok :
    partition6_p1_n30.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 1 30 = true := by decide

private def partition6_p17_n14 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 2 4 3)))
              (.prune (.transitive 0 5 2))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 2 3 4)))
              (.prune (.transitive 0 5 2)))
            (.split 11
              (.split 12
                (.prune (.transitive 3 2 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3))))
              (.prune (.transitive 0 5 2))))))
      (.prune (.transitive 0 1 4)))
    (.prune (.transitive 0 1 3)))
  (.prune (.transitive 0 1 2))
private theorem partition6_p17_n14_ok :
    partition6_p17_n14.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 17 14 = true := by decide

private def partition6_p9_n22 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 2 5 3)))
                (.prune (.transitive 0 4 3))))
            (.prune (.transitive 0 4 2)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 2 3 5)))
                (.prune (.transitive 0 4 3)))
              (.split 12
                (.split 13
                  (.prune (.transitive 3 2 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5))))
                (.prune (.transitive 0 4 3))))
            (.prune (.transitive 0 4 2))))
        (.prune (.transitive 0 1 5))))
    (.prune (.transitive 0 1 3)))
  (.prune (.transitive 0 1 2))
private theorem partition6_p9_n22_ok :
    partition6_p9_n22.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 9 22 = true := by decide

private def partition6_p25_n6 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 0 5))
                    (.full))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2))))))
    (.prune (.transitive 0 1 3)))
  (.prune (.transitive 0 1 2))
private theorem partition6_p25_n6_ok :
    partition6_p25_n6.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 25 6 = true := by decide

private def partition6_p5_n26 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 2 5 4)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 2 4 5)))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.transitive 4 2 5))
                    (.full))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 1 5)))
      (.prune (.transitive 0 1 4))))
  (.prune (.transitive 0 1 2))
private theorem partition6_p5_n26_ok :
    partition6_p5_n26.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 5 26 = true := by decide

private def partition6_p21_n10 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4))))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 5 2))))
          (.prune (.transitive 0 3 2))))
      (.prune (.transitive 0 1 4))))
  (.prune (.transitive 0 1 2))
private theorem partition6_p21_n10_ok :
    partition6_p21_n10.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 21 10 = true := by decide

private def partition6_p13_n18 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 0 3 5)))))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2)))
        (.prune (.transitive 0 1 5)))))
  (.prune (.transitive 0 1 2))
private theorem partition6_p13_n18_ok :
    partition6_p13_n18.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 13 18 = true := by decide

private def partition6_p29_n2 : Cover (PartitionObstruction 6) := .split 5
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.isolated 2))
              (.prune (.transitive 0 5 2)))
            (.prune (.transitive 0 4 2)))
          (.prune (.transitive 0 3 2))))))
  (.prune (.transitive 0 1 2))
private theorem partition6_p29_n2_ok :
    partition6_p29_n2.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 29 2 = true := by decide

private def partition6_p3_n28 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 3 5 4))))
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 3 4 5)))
                  (.split 14
                    (.prune (.transitive 4 3 5))
                    (.full))))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 1 5)))
      (.prune (.transitive 0 1 4)))
    (.prune (.transitive 0 1 3)))
private theorem partition6_p3_n28_ok :
    partition6_p3_n28.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 3 28 = true := by decide

private def partition6_p19_n12 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.split 7
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 5 4)))
                  (.prune (.transitive 0 5 3)))))
            (.prune (.transitive 0 2 4)))
          (.prune (.transitive 0 2 3))))
      (.prune (.transitive 0 1 4)))
    (.prune (.transitive 0 1 3)))
private theorem partition6_p19_n12_ok :
    partition6_p19_n12.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 19 12 = true := by decide

private def partition6_p11_n20 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.split 14
                    (.full)
                    (.prune (.transitive 0 4 5))))
                (.prune (.transitive 0 4 3)))
              (.prune (.transitive 0 2 5))))
          (.prune (.transitive 0 2 3)))
        (.prune (.transitive 0 1 5))))
    (.prune (.transitive 0 1 3)))
private theorem partition6_p11_n20_ok :
    partition6_p11_n20.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 11 20 = true := by decide

private def partition6_p27_n4 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.prune (.isolated 3))
                  (.prune (.transitive 0 5 3)))
                (.prune (.transitive 0 4 3)))))
          (.prune (.transitive 0 2 3)))))
    (.prune (.transitive 0 1 3)))
private theorem partition6_p27_n4_ok :
    partition6_p27_n4.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 27 4 = true := by decide

private def partition6_p7_n24 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.split 8
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (.isolated 4))
                    (.full))
                  (.prune (.transitive 0 3 5)))
                (.prune (.transitive 0 3 4)))
              (.prune (.transitive 0 2 5)))
            (.prune (.transitive 0 2 4))))
        (.prune (.transitive 0 1 5)))
      (.prune (.transitive 0 1 4))))
private theorem partition6_p7_n24_ok :
    partition6_p7_n24.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 7 24 = true := by decide

private def partition6_p23_n8 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.prune (.isolated 4))
                    (.prune (.transitive 0 5 4))))
                (.prune (.transitive 0 3 4))))
            (.prune (.transitive 0 2 4)))))
      (.prune (.transitive 0 1 4))))
private theorem partition6_p23_n8_ok :
    partition6_p23_n8.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 23 8 = true := by decide

private def partition6_p15_n16 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.split 14
                    (.prune (.isolated 5))
                    (.prune (.transitive 0 4 5)))
                  (.prune (.transitive 0 3 5))))
              (.prune (.transitive 0 2 5)))))
        (.prune (.transitive 0 1 5)))))
private theorem partition6_p15_n16_ok :
    partition6_p15_n16.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 15 16 = true := by decide

private def partition6_p31_n0 : Cover (PartitionObstruction 6) := .split 5
  (.prune (.transitive 1 0 2))
  (.split 6
    (.prune (.transitive 1 0 3))
    (.split 7
      (.prune (.transitive 1 0 4))
      (.split 8
        (.prune (.transitive 1 0 5))
        (.split 9
          (.prune (.transitive 2 0 3))
          (.split 10
            (.prune (.transitive 2 0 4))
            (.split 11
              (.prune (.transitive 2 0 5))
              (.split 12
                (.prune (.transitive 3 0 4))
                (.split 13
                  (.prune (.transitive 3 0 5))
                  (.split 14
                    (.prune (.transitive 4 0 5))
                    (.full))))))))))
private theorem partition6_p31_n0_ok :
    partition6_p31_n0.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 31 0 = true := by decide

private def partition6_cover : Cover (PartitionObstruction 6) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (partition6_p0_n31) (partition6_p16_n15)) (.split 4 (partition6_p8_n23) (partition6_p24_n7))) (.split 3 (.split 4 (partition6_p4_n27) (partition6_p20_n11)) (.split 4 (partition6_p12_n19) (partition6_p28_n3)))) (.split 2 (.split 3 (.split 4 (partition6_p2_n29) (partition6_p18_n13)) (.split 4 (partition6_p10_n21) (partition6_p26_n5))) (.split 3 (.split 4 (partition6_p6_n25) (partition6_p22_n9)) (.split 4 (partition6_p14_n17) (partition6_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (partition6_p1_n30) (partition6_p17_n14)) (.split 4 (partition6_p9_n22) (partition6_p25_n6))) (.split 3 (.split 4 (partition6_p5_n26) (partition6_p21_n10)) (.split 4 (partition6_p13_n18) (partition6_p29_n2)))) (.split 2 (.split 3 (.split 4 (partition6_p3_n28) (partition6_p19_n12)) (.split 4 (partition6_p11_n20) (partition6_p27_n4))) (.split 3 (.split 4 (partition6_p7_n24) (partition6_p23_n8)) (.split 4 (partition6_p15_n16) (partition6_p31_n0)))))
private theorem partition6_cover_ok :
    partition6_cover.check 15 (verifyPartition 6 layouts6 normalizations6) (partitionReject) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (partition6_p0_n31_ok) (partition6_p16_n15_ok)) (Cover.check_split (partition6_p8_n23_ok) (partition6_p24_n7_ok))) (Cover.check_split (Cover.check_split (partition6_p4_n27_ok) (partition6_p20_n11_ok)) (Cover.check_split (partition6_p12_n19_ok) (partition6_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (partition6_p2_n29_ok) (partition6_p18_n13_ok)) (Cover.check_split (partition6_p10_n21_ok) (partition6_p26_n5_ok))) (Cover.check_split (Cover.check_split (partition6_p6_n25_ok) (partition6_p22_n9_ok)) (Cover.check_split (partition6_p14_n17_ok) (partition6_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (partition6_p1_n30_ok) (partition6_p17_n14_ok)) (Cover.check_split (partition6_p9_n22_ok) (partition6_p25_n6_ok))) (Cover.check_split (Cover.check_split (partition6_p5_n26_ok) (partition6_p21_n10_ok)) (Cover.check_split (partition6_p13_n18_ok) (partition6_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (partition6_p3_n28_ok) (partition6_p19_n12_ok)) (Cover.check_split (partition6_p11_n20_ok) (partition6_p27_n4_ok))) (Cover.check_split (Cover.check_split (partition6_p7_n24_ok) (partition6_p23_n8_ok)) (Cover.check_split (partition6_p15_n16_ok) (partition6_p31_n0_ok)))))
theorem partition6_check : ∀ x : Fin 32768, verifyPartition 6 layouts6 normalizations6 x.val = true :=
  partition_coverage layouts6 normalizations6 partition6_cover partition6_cover_ok

private def graph6_0_p0_n31 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph6_0_p0_n31_ok :
    graph6_0_p0_n31.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 0 31 = true := by decide

private def graph6_0_p16_n15 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.prune (0, 5, 0)))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p16_n15_ok :
    graph6_0_p16_n15.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 16 15 = true := by decide

private def graph6_0_p8_n23 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.prune (0, 4, 0)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.prune (0, 4, 0)))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p8_n23_ok :
    graph6_0_p8_n23.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 8 23 = true := by decide

private def graph6_0_p24_n7 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.prune (0, 4, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.prune (0, 4, 0))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0))))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p24_n7_ok :
    graph6_0_p24_n7.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 24 7 = true := by decide

private def graph6_0_p4_n27 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.prune (0, 4, 0)))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0))))
    (.prune (0, 3, 0)))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p4_n27_ok :
    graph6_0_p4_n27.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 4 27 = true := by decide

private def graph6_0_p20_n11 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0))))
          (.prune (0, 3, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p20_n11_ok :
    graph6_0_p20_n11.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 20 11 = true := by decide

private def graph6_0_p12_n19 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.prune (0, 4, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))))
          (.prune (0, 3, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.prune (0, 4, 0)))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0))))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p12_n19_ok :
    graph6_0_p12_n19.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 12 19 = true := by decide

private def graph6_0_p28_n3 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p28_n3_ok :
    graph6_0_p28_n3.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 28 3 = true := by decide

private def graph6_0_p2_n29 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.prune (0, 2, 0))
private theorem graph6_0_p2_n29_ok :
    graph6_0_p2_n29.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 2 29 = true := by decide

private def graph6_0_p18_n13 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p18_n13_ok :
    graph6_0_p18_n13.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 18 13 = true := by decide

private def graph6_0_p10_n21 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0))))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0))))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p10_n21_ok :
    graph6_0_p10_n21.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 10 21 = true := by decide

private def graph6_0_p26_n5 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p26_n5_ok :
    graph6_0_p26_n5.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 26 5 = true := by decide

private def graph6_0_p6_n25 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p6_n25_ok :
    graph6_0_p6_n25.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 6 25 = true := by decide

private def graph6_0_p22_n9 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.prune (0, 0, 4))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p22_n9_ok :
    graph6_0_p22_n9.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 22 9 = true := by decide

private def graph6_0_p14_n17 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p14_n17_ok :
    graph6_0_p14_n17.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 14 17 = true := by decide

private def graph6_0_p30_n1 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))))
private theorem graph6_0_p30_n1_ok :
    graph6_0_p30_n1.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 30 1 = true := by decide

private def graph6_0_p1_n30 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph6_0_p1_n30_ok :
    graph6_0_p1_n30.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 1 30 = true := by decide

private def graph6_0_p17_n14 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.prune (0, 5, 0)))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p17_n14_ok :
    graph6_0_p17_n14.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 17 14 = true := by decide

private def graph6_0_p9_n22 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.prune (0, 4, 0)))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0))))
            (.prune (0, 4, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p9_n22_ok :
    graph6_0_p9_n22.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 9 22 = true := by decide

private def graph6_0_p25_n6 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0))))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0))))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p25_n6_ok :
    graph6_0_p25_n6.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 25 6 = true := by decide

private def graph6_0_p5_n26 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))))
          (.prune (0, 3, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p5_n26_ok :
    graph6_0_p5_n26.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 5 26 = true := by decide

private def graph6_0_p21_n10 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))
                  (.prune (0, 3, 0)))))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p21_n10_ok :
    graph6_0_p21_n10.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 21 10 = true := by decide

private def graph6_0_p13_n18 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))
                (.prune (0, 4, 0))))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0)))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))
                (.prune (0, 3, 0))))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p13_n18_ok :
    graph6_0_p13_n18.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 13 18 = true := by decide

private def graph6_0_p29_n2 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p29_n2_ok :
    graph6_0_p29_n2.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 29 2 = true := by decide

private def graph6_0_p3_n28 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))
          (.prune (0, 2, 0)))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0)))
    (.prune (0, 1, 0)))
private theorem graph6_0_p3_n28_ok :
    graph6_0_p3_n28.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 3 28 = true := by decide

private def graph6_0_p19_n12 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0)))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.prune (0, 5, 0))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.prune (0, 0, 4))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0))))
          (.split 10
            (.prune (0, 0, 4))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p19_n12_ok :
    graph6_0_p19_n12.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 19 12 = true := by decide

private def graph6_0_p11_n20 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0))))))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.prune (0, 4, 0)))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p11_n20_ok :
    graph6_0_p11_n20.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 11 20 = true := by decide

private def graph6_0_p27_n4 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))))))
  (.split 6
    (.prune (0, 0, 3))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p27_n4_ok :
    graph6_0_p27_n4.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 27 4 = true := by decide

private def graph6_0_p7_n24 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.full)
                    (.prune (0, 4, 0)))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0)))
              (.prune (0, 2, 0))))))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.prune (0, 3, 0))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0))))
          (.split 10
            (.prune (0, 0, 4))
            (.prune (0, 2, 0)))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0))))
          (.split 10
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0))))
          (.split 10
            (.prune (0, 0, 4))
            (.prune (0, 2, 0))))
        (.prune (0, 1, 0)))
      (.prune (0, 1, 0))))
private theorem graph6_0_p7_n24_ok :
    graph6_0_p7_n24.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 7 24 = true := by decide

private def graph6_0_p23_n8 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 4))
                (.split 13
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))
                  (.prune (0, 3, 0))))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.prune (0, 0, 4))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p23_n8_ok :
    graph6_0_p23_n8.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 23 8 = true := by decide

private def graph6_0_p15_n16 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))
                (.split 13
                  (.prune (0, 0, 5))
                  (.prune (0, 3, 0))))))))))
  (.split 6
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 3))
          (.split 10
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full)))))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0)))))))
    (.split 7
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))))
          (.split 10
            (.prune (0, 0, 4))
            (.split 11
              (.prune (0, 0, 5))
              (.prune (0, 2, 0))))))
      (.split 8
        (.prune (0, 0, 5))
        (.prune (0, 1, 0)))))
private theorem graph6_0_p15_n16_ok :
    graph6_0_p15_n16.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 15 16 = true := by decide

private def graph6_0_p31_n0 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (0, 0, 1))
    (.split 7
      (.prune (0, 0, 1))
      (.split 8
        (.prune (0, 0, 1))
        (.split 9
          (.prune (0, 0, 2))
          (.split 10
            (.prune (0, 0, 2))
            (.split 11
              (.prune (0, 0, 2))
              (.split 12
                (.prune (0, 0, 3))
                (.split 13
                  (.prune (0, 0, 3))
                  (.split 14
                    (.prune (0, 0, 4))
                    (.full))))))))))
private theorem graph6_0_p31_n0_ok :
    graph6_0_p31_n0.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 31 0 = true := by decide

private def graph6_0_cover : Cover (CountObstruction 6) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph6_0_p0_n31) (graph6_0_p16_n15)) (.split 4 (graph6_0_p8_n23) (graph6_0_p24_n7))) (.split 3 (.split 4 (graph6_0_p4_n27) (graph6_0_p20_n11)) (.split 4 (graph6_0_p12_n19) (graph6_0_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph6_0_p2_n29) (graph6_0_p18_n13)) (.split 4 (graph6_0_p10_n21) (graph6_0_p26_n5))) (.split 3 (.split 4 (graph6_0_p6_n25) (graph6_0_p22_n9)) (.split 4 (graph6_0_p14_n17) (graph6_0_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph6_0_p1_n30) (graph6_0_p17_n14)) (.split 4 (graph6_0_p9_n22) (graph6_0_p25_n6))) (.split 3 (.split 4 (graph6_0_p5_n26) (graph6_0_p21_n10)) (.split 4 (graph6_0_p13_n18) (graph6_0_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph6_0_p3_n28) (graph6_0_p19_n12)) (.split 4 (graph6_0_p11_n20) (graph6_0_p27_n4))) (.split 3 (.split 4 (graph6_0_p7_n24) (graph6_0_p23_n8)) (.split 4 (graph6_0_p15_n16) (graph6_0_p31_n0)))))
private theorem graph6_0_cover_ok :
    graph6_0_cover.check 15 (verifyGraph 6 layout6_0) (countReject layout6_0.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_0_p0_n31_ok) (graph6_0_p16_n15_ok)) (Cover.check_split (graph6_0_p8_n23_ok) (graph6_0_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph6_0_p4_n27_ok) (graph6_0_p20_n11_ok)) (Cover.check_split (graph6_0_p12_n19_ok) (graph6_0_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_0_p2_n29_ok) (graph6_0_p18_n13_ok)) (Cover.check_split (graph6_0_p10_n21_ok) (graph6_0_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph6_0_p6_n25_ok) (graph6_0_p22_n9_ok)) (Cover.check_split (graph6_0_p14_n17_ok) (graph6_0_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_0_p1_n30_ok) (graph6_0_p17_n14_ok)) (Cover.check_split (graph6_0_p9_n22_ok) (graph6_0_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph6_0_p5_n26_ok) (graph6_0_p21_n10_ok)) (Cover.check_split (graph6_0_p13_n18_ok) (graph6_0_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_0_p3_n28_ok) (graph6_0_p19_n12_ok)) (Cover.check_split (graph6_0_p11_n20_ok) (graph6_0_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph6_0_p7_n24_ok) (graph6_0_p23_n8_ok)) (Cover.check_split (graph6_0_p15_n16_ok) (graph6_0_p31_n0_ok)))))
theorem graph6_0_check : ∀ x : Fin 32768, verifyGraph 6 layout6_0 x.val = true :=
  graph_coverage layout6_0 graph6_0_cover graph6_0_cover_ok

private def graph6_1_p0_n31 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_1_p0_n31_ok :
    graph6_1_p0_n31.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 0 31 = true := by decide

private def graph6_1_p16_n15 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 5, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.prune (2, 1, 0)))
private theorem graph6_1_p16_n15_ok :
    graph6_1_p16_n15.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 16 15 = true := by decide

private def graph6_1_p8_n23 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 4, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.prune (2, 1, 0)))
private theorem graph6_1_p8_n23_ok :
    graph6_1_p8_n23.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 8 23 = true := by decide

private def graph6_1_p24_n7 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 4, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))
      (.prune (0, 4, 2))))
private theorem graph6_1_p24_n7_ok :
    graph6_1_p24_n7.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 24 7 = true := by decide

private def graph6_1_p4_n27 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.prune (2, 1, 0)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p4_n27_ok :
    graph6_1_p4_n27.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 4 27 = true := by decide

private def graph6_1_p20_n11 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2))))
    (.prune (0, 3, 2)))
private theorem graph6_1_p20_n11_ok :
    graph6_1_p20_n11.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 20 11 = true := by decide

private def graph6_1_p12_n19 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p12_n19_ok :
    graph6_1_p12_n19.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 12 19 = true := by decide

private def graph6_1_p28_n3 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (2, 0, 1))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p28_n3_ok :
    graph6_1_p28_n3.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 28 3 = true := by decide

private def graph6_1_p2_n29 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.prune (2, 1, 0))))
  (.prune (0, 2, 3))
private theorem graph6_1_p2_n29_ok :
    graph6_1_p2_n29.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 2 29 = true := by decide

private def graph6_1_p18_n13 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))))
  (.prune (0, 2, 3))
private theorem graph6_1_p18_n13_ok :
    graph6_1_p18_n13.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 18 13 = true := by decide

private def graph6_1_p10_n21 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))
      (.prune (0, 4, 2))))
  (.prune (0, 2, 3))
private theorem graph6_1_p10_n21_ok :
    graph6_1_p10_n21.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 10 21 = true := by decide

private def graph6_1_p26_n5 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (2, 0, 1))
      (.prune (0, 4, 2))))
  (.prune (0, 2, 3))
private theorem graph6_1_p26_n5_ok :
    graph6_1_p26_n5.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 26 5 = true := by decide

private def graph6_1_p6_n25 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 4))
private theorem graph6_1_p6_n25_ok :
    graph6_1_p6_n25.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 6 25 = true := by decide

private def graph6_1_p22_n9 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 4))
private theorem graph6_1_p22_n9_ok :
    graph6_1_p22_n9.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 22 9 = true := by decide

private def graph6_1_p14_n17 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 5))
private theorem graph6_1_p14_n17_ok :
    graph6_1_p14_n17.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 14 17 = true := by decide

private def graph6_1_p30_n1 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))))
private theorem graph6_1_p30_n1_ok :
    graph6_1_p30_n1.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 30 1 = true := by decide

private def graph6_1_p1_n30 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_1_p1_n30_ok :
    graph6_1_p1_n30.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 1 30 = true := by decide

private def graph6_1_p17_n14 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 5, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.prune (2, 1, 0)))
private theorem graph6_1_p17_n14_ok :
    graph6_1_p17_n14.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 17 14 = true := by decide

private def graph6_1_p9_n22 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 4, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.prune (2, 1, 0)))
private theorem graph6_1_p9_n22_ok :
    graph6_1_p9_n22.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 9 22 = true := by decide

private def graph6_1_p25_n6 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 4, 2))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))
      (.prune (0, 4, 2))))
private theorem graph6_1_p25_n6_ok :
    graph6_1_p25_n6.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 25 6 = true := by decide

private def graph6_1_p5_n26 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.prune (2, 1, 0)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p5_n26_ok :
    graph6_1_p5_n26.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 5 26 = true := by decide

private def graph6_1_p21_n10 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2))))
    (.prune (0, 3, 2)))
private theorem graph6_1_p21_n10_ok :
    graph6_1_p21_n10.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 21 10 = true := by decide

private def graph6_1_p13_n18 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p13_n18_ok :
    graph6_1_p13_n18.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 13 18 = true := by decide

private def graph6_1_p29_n2 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (2, 0, 1))
      (.prune (0, 4, 2)))
    (.prune (0, 3, 2)))
private theorem graph6_1_p29_n2_ok :
    graph6_1_p29_n2.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 29 2 = true := by decide

private def graph6_1_p3_n28 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.prune (2, 1, 0))))
  (.prune (0, 2, 3))
private theorem graph6_1_p3_n28_ok :
    graph6_1_p3_n28.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 3 28 = true := by decide

private def graph6_1_p19_n12 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))
        (.prune (0, 5, 2)))))
  (.prune (0, 2, 3))
private theorem graph6_1_p19_n12_ok :
    graph6_1_p19_n12.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 19 12 = true := by decide

private def graph6_1_p11_n20 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))
      (.prune (0, 4, 2))))
  (.prune (0, 2, 3))
private theorem graph6_1_p11_n20_ok :
    graph6_1_p11_n20.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 11 20 = true := by decide

private def graph6_1_p27_n4 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (2, 0, 1))
      (.prune (0, 4, 2))))
  (.prune (0, 2, 3))
private theorem graph6_1_p27_n4_ok :
    graph6_1_p27_n4.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 27 4 = true := by decide

private def graph6_1_p7_n24 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))))))))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 4))
private theorem graph6_1_p7_n24_ok :
    graph6_1_p7_n24.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 7 24 = true := by decide

private def graph6_1_p23_n8 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 4))
private theorem graph6_1_p23_n8_ok :
    graph6_1_p23_n8.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 23 8 = true := by decide

private def graph6_1_p15_n16 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (2, 0, 1))
    (.prune (0, 3, 2)))
  (.prune (0, 2, 5))
private theorem graph6_1_p15_n16_ok :
    graph6_1_p15_n16.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 15 16 = true := by decide

private def graph6_1_p31_n0 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 2, 4))
      (.split 8
        (.prune (0, 2, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.prune (2, 5, 2)))
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2))))
                (.prune (2, 4, 2)))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.full)
                    (.prune (2, 4, 2)))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))
                (.prune (2, 3, 2)))
              (.split 12
                (.prune (2, 2, 4))
                (.split 13
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))
                  (.prune (2, 3, 2)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full)))
                (.split 13
                  (.prune (2, 2, 5))
                  (.prune (2, 3, 2))))
              (.split 12
                (.prune (2, 2, 3))
                (.split 13
                  (.prune (2, 2, 3))
                  (.split 14
                    (.prune (2, 2, 4))
                    (.full))))))))))
private theorem graph6_1_p31_n0_ok :
    graph6_1_p31_n0.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 31 0 = true := by decide

private def graph6_1_cover : Cover (CountObstruction 6) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph6_1_p0_n31) (graph6_1_p16_n15)) (.split 4 (graph6_1_p8_n23) (graph6_1_p24_n7))) (.split 3 (.split 4 (graph6_1_p4_n27) (graph6_1_p20_n11)) (.split 4 (graph6_1_p12_n19) (graph6_1_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph6_1_p2_n29) (graph6_1_p18_n13)) (.split 4 (graph6_1_p10_n21) (graph6_1_p26_n5))) (.split 3 (.split 4 (graph6_1_p6_n25) (graph6_1_p22_n9)) (.split 4 (graph6_1_p14_n17) (graph6_1_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph6_1_p1_n30) (graph6_1_p17_n14)) (.split 4 (graph6_1_p9_n22) (graph6_1_p25_n6))) (.split 3 (.split 4 (graph6_1_p5_n26) (graph6_1_p21_n10)) (.split 4 (graph6_1_p13_n18) (graph6_1_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph6_1_p3_n28) (graph6_1_p19_n12)) (.split 4 (graph6_1_p11_n20) (graph6_1_p27_n4))) (.split 3 (.split 4 (graph6_1_p7_n24) (graph6_1_p23_n8)) (.split 4 (graph6_1_p15_n16) (graph6_1_p31_n0)))))
private theorem graph6_1_cover_ok :
    graph6_1_cover.check 15 (verifyGraph 6 layout6_1) (countReject layout6_1.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_1_p0_n31_ok) (graph6_1_p16_n15_ok)) (Cover.check_split (graph6_1_p8_n23_ok) (graph6_1_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph6_1_p4_n27_ok) (graph6_1_p20_n11_ok)) (Cover.check_split (graph6_1_p12_n19_ok) (graph6_1_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_1_p2_n29_ok) (graph6_1_p18_n13_ok)) (Cover.check_split (graph6_1_p10_n21_ok) (graph6_1_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph6_1_p6_n25_ok) (graph6_1_p22_n9_ok)) (Cover.check_split (graph6_1_p14_n17_ok) (graph6_1_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_1_p1_n30_ok) (graph6_1_p17_n14_ok)) (Cover.check_split (graph6_1_p9_n22_ok) (graph6_1_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph6_1_p5_n26_ok) (graph6_1_p21_n10_ok)) (Cover.check_split (graph6_1_p13_n18_ok) (graph6_1_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_1_p3_n28_ok) (graph6_1_p19_n12_ok)) (Cover.check_split (graph6_1_p11_n20_ok) (graph6_1_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph6_1_p7_n24_ok) (graph6_1_p23_n8_ok)) (Cover.check_split (graph6_1_p15_n16_ok) (graph6_1_p31_n0_ok)))))
theorem graph6_1_check : ∀ x : Fin 32768, verifyGraph 6 layout6_1 x.val = true :=
  graph_coverage layout6_1 graph6_1_cover graph6_1_cover_ok

private def graph6_2_p0_n31 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3)))
          (.prune (3, 2, 0)))
        (.prune (3, 1, 0)))
      (.prune (3, 1, 0)))
    (.prune (3, 1, 0)))
  (.prune (0, 1, 0))
private theorem graph6_2_p0_n31_ok :
    graph6_2_p0_n31.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 0 31 = true := by decide

private def graph6_2_p16_n15 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.prune (0, 5, 3)))
      (.split 8
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3))))
        (.prune (0, 5, 3))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))
          (.prune (0, 3, 4)))
        (.prune (0, 5, 4)))
      (.prune (3, 1, 0))))
  (.prune (0, 1, 0))
private theorem graph6_2_p16_n15_ok :
    graph6_2_p16_n15.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 16 15 = true := by decide

private def graph6_2_p8_n23 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3)))))
      (.prune (0, 4, 3)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3)))
          (.prune (0, 3, 5)))
        (.prune (3, 1, 0)))
      (.prune (3, 1, 0))))
  (.prune (0, 1, 0))
private theorem graph6_2_p8_n23_ok :
    graph6_2_p8_n23.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 8 23 = true := by decide

private def graph6_2_p24_n7 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.prune (0, 4, 3)))
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 5, 3))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))))
      (.split 8
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3))))
        (.prune (3, 1, 0)))))
  (.prune (0, 1, 0))
private theorem graph6_2_p24_n7_ok :
    graph6_2_p24_n7.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 24 7 = true := by decide

private def graph6_2_p4_n27 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))
          (.prune (0, 3, 4))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3)))
          (.prune (0, 3, 5)))
        (.prune (3, 1, 0))))
    (.split 7
      (.prune (0, 3, 4))
      (.prune (3, 1, 0))))
  (.prune (0, 1, 0))
private theorem graph6_2_p4_n27_ok :
    graph6_2_p4_n27.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 4 27 = true := by decide

private def graph6_2_p20_n11 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 5, 3))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))))))
    (.split 7
      (.prune (0, 3, 4))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))
          (.prune (0, 3, 4)))
        (.prune (3, 1, 0)))))
  (.prune (0, 1, 0))
private theorem graph6_2_p20_n11_ok :
    graph6_2_p20_n11.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 20 11 = true := by decide

private def graph6_2_p12_n19 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3))))))
    (.split 7
      (.split 8
        (.prune (0, 3, 5))
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))
          (.prune (0, 3, 4))))
      (.split 8
        (.prune (0, 3, 5))
        (.prune (3, 1, 0)))))
  (.prune (0, 1, 0))
private theorem graph6_2_p12_n19_ok :
    graph6_2_p12_n19.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 12 19 = true := by decide

private def graph6_2_p28_n3 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (3, 0, 1))
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (3, 0, 2))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))))))
  (.prune (0, 1, 0))
private theorem graph6_2_p28_n3_ok :
    graph6_2_p28_n3.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 28 3 = true := by decide

private def graph6_2_p2_n29 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p2_n29_ok :
    graph6_2_p2_n29.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 2 29 = true := by decide

private def graph6_2_p18_n13 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p18_n13_ok :
    graph6_2_p18_n13.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 18 13 = true := by decide

private def graph6_2_p10_n21 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p10_n21_ok :
    graph6_2_p10_n21.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 10 21 = true := by decide

private def graph6_2_p26_n5 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p26_n5_ok :
    graph6_2_p26_n5.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 26 5 = true := by decide

private def graph6_2_p6_n25 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p6_n25_ok :
    graph6_2_p6_n25.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 6 25 = true := by decide

private def graph6_2_p22_n9 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p22_n9_ok :
    graph6_2_p22_n9.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 22 9 = true := by decide

private def graph6_2_p14_n17 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p14_n17_ok :
    graph6_2_p14_n17.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 14 17 = true := by decide

private def graph6_2_p30_n1 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.prune (0, 2, 0))
private theorem graph6_2_p30_n1_ok :
    graph6_2_p30_n1.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 30 1 = true := by decide

private def graph6_2_p1_n30 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p1_n30_ok :
    graph6_2_p1_n30.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 1 30 = true := by decide

private def graph6_2_p17_n14 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p17_n14_ok :
    graph6_2_p17_n14.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 17 14 = true := by decide

private def graph6_2_p9_n22 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p9_n22_ok :
    graph6_2_p9_n22.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 9 22 = true := by decide

private def graph6_2_p25_n6 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p25_n6_ok :
    graph6_2_p25_n6.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 25 6 = true := by decide

private def graph6_2_p5_n26 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p5_n26_ok :
    graph6_2_p5_n26.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 5 26 = true := by decide

private def graph6_2_p21_n10 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p21_n10_ok :
    graph6_2_p21_n10.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 21 10 = true := by decide

private def graph6_2_p13_n18 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p13_n18_ok :
    graph6_2_p13_n18.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 13 18 = true := by decide

private def graph6_2_p29_n2 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 2))
  (.prune (0, 1, 0))
private theorem graph6_2_p29_n2_ok :
    graph6_2_p29_n2.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 29 2 = true := by decide

private def graph6_2_p3_n28 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3)))
          (.prune (3, 2, 0)))
        (.prune (3, 1, 0)))
      (.prune (3, 1, 0)))
    (.prune (3, 1, 0)))
private theorem graph6_2_p3_n28_ok :
    graph6_2_p3_n28.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 3 28 = true := by decide

private def graph6_2_p19_n12 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.prune (0, 5, 3)))
      (.split 8
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3))))
        (.prune (0, 5, 3))))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))
          (.prune (0, 3, 4)))
        (.prune (0, 5, 4)))
      (.prune (3, 1, 0))))
private theorem graph6_2_p19_n12_ok :
    graph6_2_p19_n12.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 19 12 = true := by decide

private def graph6_2_p11_n20 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))
            (.prune (0, 4, 3)))))
      (.prune (0, 4, 3)))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3)))
          (.prune (0, 3, 5)))
        (.prune (3, 1, 0)))
      (.prune (3, 1, 0))))
private theorem graph6_2_p11_n20_ok :
    graph6_2_p11_n20.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 11 20 = true := by decide

private def graph6_2_p27_n4 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.prune (0, 4, 3)))
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 5, 3))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))))
      (.split 8
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3))))
        (.prune (3, 1, 0)))))
private theorem graph6_2_p27_n4_ok :
    graph6_2_p27_n4.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 27 4 = true := by decide

private def graph6_2_p7_n24 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3))))
          (.prune (0, 3, 4))))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3)))
          (.prune (0, 3, 5)))
        (.prune (3, 1, 0))))
    (.split 7
      (.prune (0, 3, 4))
      (.prune (3, 1, 0))))
private theorem graph6_2_p7_n24_ok :
    graph6_2_p7_n24.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 7 24 = true := by decide

private def graph6_2_p23_n8 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (0, 5, 3))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))
              (.prune (0, 5, 3)))))))
    (.split 7
      (.prune (0, 3, 4))
      (.split 8
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))
          (.prune (0, 3, 4)))
        (.prune (3, 1, 0)))))
private theorem graph6_2_p23_n8_ok :
    graph6_2_p23_n8.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 23 8 = true := by decide

private def graph6_2_p15_n16 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.prune (0, 4, 3))
          (.split 10
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full)))))
            (.prune (0, 4, 3))))))
    (.split 7
      (.split 8
        (.prune (0, 3, 5))
        (.split 9
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))
          (.prune (0, 3, 4))))
      (.split 8
        (.prune (0, 3, 5))
        (.prune (3, 1, 0)))))
private theorem graph6_2_p15_n16_ok :
    graph6_2_p15_n16.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 15 16 = true := by decide

private def graph6_2_p31_n0 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 0, 1))
  (.split 6
    (.prune (3, 0, 1))
    (.split 7
      (.prune (3, 0, 1))
      (.split 8
        (.prune (3, 0, 1))
        (.split 9
          (.prune (3, 0, 2))
          (.split 10
            (.prune (0, 3, 4))
            (.split 11
              (.prune (0, 3, 5))
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.prune (3, 5, 3))))
                (.split 13
                  (.split 14
                    (.prune (3, 3, 5))
                    (.prune (3, 4, 3)))
                  (.split 14
                    (.prune (3, 3, 4))
                    (.full))))))))))
private theorem graph6_2_p31_n0_ok :
    graph6_2_p31_n0.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 31 0 = true := by decide

private def graph6_2_cover : Cover (CountObstruction 6) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph6_2_p0_n31) (graph6_2_p16_n15)) (.split 4 (graph6_2_p8_n23) (graph6_2_p24_n7))) (.split 3 (.split 4 (graph6_2_p4_n27) (graph6_2_p20_n11)) (.split 4 (graph6_2_p12_n19) (graph6_2_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph6_2_p2_n29) (graph6_2_p18_n13)) (.split 4 (graph6_2_p10_n21) (graph6_2_p26_n5))) (.split 3 (.split 4 (graph6_2_p6_n25) (graph6_2_p22_n9)) (.split 4 (graph6_2_p14_n17) (graph6_2_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph6_2_p1_n30) (graph6_2_p17_n14)) (.split 4 (graph6_2_p9_n22) (graph6_2_p25_n6))) (.split 3 (.split 4 (graph6_2_p5_n26) (graph6_2_p21_n10)) (.split 4 (graph6_2_p13_n18) (graph6_2_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph6_2_p3_n28) (graph6_2_p19_n12)) (.split 4 (graph6_2_p11_n20) (graph6_2_p27_n4))) (.split 3 (.split 4 (graph6_2_p7_n24) (graph6_2_p23_n8)) (.split 4 (graph6_2_p15_n16) (graph6_2_p31_n0)))))
private theorem graph6_2_cover_ok :
    graph6_2_cover.check 15 (verifyGraph 6 layout6_2) (countReject layout6_2.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_2_p0_n31_ok) (graph6_2_p16_n15_ok)) (Cover.check_split (graph6_2_p8_n23_ok) (graph6_2_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph6_2_p4_n27_ok) (graph6_2_p20_n11_ok)) (Cover.check_split (graph6_2_p12_n19_ok) (graph6_2_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_2_p2_n29_ok) (graph6_2_p18_n13_ok)) (Cover.check_split (graph6_2_p10_n21_ok) (graph6_2_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph6_2_p6_n25_ok) (graph6_2_p22_n9_ok)) (Cover.check_split (graph6_2_p14_n17_ok) (graph6_2_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_2_p1_n30_ok) (graph6_2_p17_n14_ok)) (Cover.check_split (graph6_2_p9_n22_ok) (graph6_2_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph6_2_p5_n26_ok) (graph6_2_p21_n10_ok)) (Cover.check_split (graph6_2_p13_n18_ok) (graph6_2_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_2_p3_n28_ok) (graph6_2_p19_n12_ok)) (Cover.check_split (graph6_2_p11_n20_ok) (graph6_2_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph6_2_p7_n24_ok) (graph6_2_p23_n8_ok)) (Cover.check_split (graph6_2_p15_n16_ok) (graph6_2_p31_n0_ok)))))
theorem graph6_2_check : ∀ x : Fin 32768, verifyGraph 6 layout6_2 x.val = true :=
  graph_coverage layout6_2 graph6_2_cover graph6_2_cover_ok

private def graph6_3_p0_n31 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p0_n31_ok :
    graph6_3_p0_n31.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 0 31 = true := by decide

private def graph6_3_p16_n15 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4))))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p16_n15_ok :
    graph6_3_p16_n15.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 16 15 = true := by decide

private def graph6_3_p8_n23 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p8_n23_ok :
    graph6_3_p8_n23.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 8 23 = true := by decide

private def graph6_3_p24_n7 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p24_n7_ok :
    graph6_3_p24_n7.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 24 7 = true := by decide

private def graph6_3_p4_n27 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0)))
    (.prune (0, 3, 2)))
private theorem graph6_3_p4_n27_ok :
    graph6_3_p4_n27.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 4 27 = true := by decide

private def graph6_3_p20_n11 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4))))
    (.prune (0, 3, 2)))
private theorem graph6_3_p20_n11_ok :
    graph6_3_p20_n11.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 20 11 = true := by decide

private def graph6_3_p12_n19 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5)))
    (.prune (0, 3, 2)))
private theorem graph6_3_p12_n19_ok :
    graph6_3_p12_n19.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 12 19 = true := by decide

private def graph6_3_p28_n3 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))))
    (.prune (0, 3, 2)))
private theorem graph6_3_p28_n3_ok :
    graph6_3_p28_n3.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 28 3 = true := by decide

private def graph6_3_p2_n29 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0))))
  (.prune (0, 2, 3))
private theorem graph6_3_p2_n29_ok :
    graph6_3_p2_n29.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 2 29 = true := by decide

private def graph6_3_p18_n13 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))))
  (.prune (0, 2, 3))
private theorem graph6_3_p18_n13_ok :
    graph6_3_p18_n13.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 18 13 = true := by decide

private def graph6_3_p10_n21 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5))))
  (.prune (0, 2, 3))
private theorem graph6_3_p10_n21_ok :
    graph6_3_p10_n21.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 10 21 = true := by decide

private def graph6_3_p26_n5 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))))
  (.prune (0, 2, 3))
private theorem graph6_3_p26_n5_ok :
    graph6_3_p26_n5.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 26 5 = true := by decide

private def graph6_3_p6_n25 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0))))
private theorem graph6_3_p6_n25_ok :
    graph6_3_p6_n25.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 6 25 = true := by decide

private def graph6_3_p22_n9 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))))
private theorem graph6_3_p22_n9_ok :
    graph6_3_p22_n9.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 22 9 = true := by decide

private def graph6_3_p14_n17 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5))))
private theorem graph6_3_p14_n17_ok :
    graph6_3_p14_n17.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 14 17 = true := by decide

private def graph6_3_p30_n1 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))))
private theorem graph6_3_p30_n1_ok :
    graph6_3_p30_n1.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 30 1 = true := by decide

private def graph6_3_p1_n30 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p1_n30_ok :
    graph6_3_p1_n30.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 1 30 = true := by decide

private def graph6_3_p17_n14 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4))))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p17_n14_ok :
    graph6_3_p17_n14.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 17 14 = true := by decide

private def graph6_3_p9_n22 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5)))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p9_n22_ok :
    graph6_3_p9_n22.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 9 22 = true := by decide

private def graph6_3_p25_n6 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))))
    (.prune (0, 3, 2)))
  (.prune (2, 1, 0))
private theorem graph6_3_p25_n6_ok :
    graph6_3_p25_n6.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 25 6 = true := by decide

private def graph6_3_p5_n26 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0)))
    (.prune (0, 3, 2)))
private theorem graph6_3_p5_n26_ok :
    graph6_3_p5_n26.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 5 26 = true := by decide

private def graph6_3_p21_n10 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4))))
    (.prune (0, 3, 2)))
private theorem graph6_3_p21_n10_ok :
    graph6_3_p21_n10.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 21 10 = true := by decide

private def graph6_3_p13_n18 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5)))
    (.prune (0, 3, 2)))
private theorem graph6_3_p13_n18_ok :
    graph6_3_p13_n18.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 13 18 = true := by decide

private def graph6_3_p29_n2 : Cover (CountObstruction 6) := .split 5
  (.prune (0, 3, 2))
  (.split 6
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))))
    (.prune (0, 3, 2)))
private theorem graph6_3_p29_n2_ok :
    graph6_3_p29_n2.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 29 2 = true := by decide

private def graph6_3_p3_n28 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0))))
  (.prune (0, 2, 3))
private theorem graph6_3_p3_n28_ok :
    graph6_3_p3_n28.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 3 28 = true := by decide

private def graph6_3_p19_n12 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))))
  (.prune (0, 2, 3))
private theorem graph6_3_p19_n12_ok :
    graph6_3_p19_n12.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 19 12 = true := by decide

private def graph6_3_p11_n20 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5))))
  (.prune (0, 2, 3))
private theorem graph6_3_p11_n20_ok :
    graph6_3_p11_n20.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 11 20 = true := by decide

private def graph6_3_p27_n4 : Cover (CountObstruction 6) := .split 5
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))))
  (.prune (0, 2, 3))
private theorem graph6_3_p27_n4_ok :
    graph6_3_p27_n4.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 27 4 = true := by decide

private def graph6_3_p7_n24 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))
      (.prune (4, 1, 0))))
private theorem graph6_3_p7_n24_ok :
    graph6_3_p7_n24.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 7 24 = true := by decide

private def graph6_3_p23_n8 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (0, 5, 4))
      (.split 8
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))))))
        (.prune (0, 5, 4)))))
private theorem graph6_3_p23_n8_ok :
    graph6_3_p23_n8.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 23 8 = true := by decide

private def graph6_3_p15_n16 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))
      (.prune (0, 4, 5))))
private theorem graph6_3_p15_n16_ok :
    graph6_3_p15_n16.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 15 16 = true := by decide

private def graph6_3_p31_n0 : Cover (CountObstruction 6) := .split 5
  (.prune (2, 0, 1))
  (.split 6
    (.prune (0, 2, 3))
    (.split 7
      (.prune (4, 0, 1))
      (.split 8
        (.prune (0, 4, 5))
        (.split 9
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))
          (.split 10
            (.split 11
              (.split 12
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))
                (.prune (4, 3, 2)))
              (.split 12
                (.prune (2, 5, 4))
                (.split 13
                  (.split 14
                    (.full)
                    (.full))
                  (.prune (2, 5, 4)))))
            (.split 11
              (.split 12
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full)))
                (.prune (2, 4, 5)))
              (.split 12
                (.prune (4, 2, 3))
                (.split 13
                  (.prune (2, 4, 5))
                  (.split 14
                    (.full)
                    (.full))))))))))
private theorem graph6_3_p31_n0_ok :
    graph6_3_p31_n0.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 31 0 = true := by decide

private def graph6_3_cover : Cover (CountObstruction 6) := .split 0 (.split 1 (.split 2 (.split 3 (.split 4 (graph6_3_p0_n31) (graph6_3_p16_n15)) (.split 4 (graph6_3_p8_n23) (graph6_3_p24_n7))) (.split 3 (.split 4 (graph6_3_p4_n27) (graph6_3_p20_n11)) (.split 4 (graph6_3_p12_n19) (graph6_3_p28_n3)))) (.split 2 (.split 3 (.split 4 (graph6_3_p2_n29) (graph6_3_p18_n13)) (.split 4 (graph6_3_p10_n21) (graph6_3_p26_n5))) (.split 3 (.split 4 (graph6_3_p6_n25) (graph6_3_p22_n9)) (.split 4 (graph6_3_p14_n17) (graph6_3_p30_n1))))) (.split 1 (.split 2 (.split 3 (.split 4 (graph6_3_p1_n30) (graph6_3_p17_n14)) (.split 4 (graph6_3_p9_n22) (graph6_3_p25_n6))) (.split 3 (.split 4 (graph6_3_p5_n26) (graph6_3_p21_n10)) (.split 4 (graph6_3_p13_n18) (graph6_3_p29_n2)))) (.split 2 (.split 3 (.split 4 (graph6_3_p3_n28) (graph6_3_p19_n12)) (.split 4 (graph6_3_p11_n20) (graph6_3_p27_n4))) (.split 3 (.split 4 (graph6_3_p7_n24) (graph6_3_p23_n8)) (.split 4 (graph6_3_p15_n16) (graph6_3_p31_n0)))))
private theorem graph6_3_cover_ok :
    graph6_3_cover.check 15 (verifyGraph 6 layout6_3) (countReject layout6_3.partition) 0 0 = true :=
  Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_3_p0_n31_ok) (graph6_3_p16_n15_ok)) (Cover.check_split (graph6_3_p8_n23_ok) (graph6_3_p24_n7_ok))) (Cover.check_split (Cover.check_split (graph6_3_p4_n27_ok) (graph6_3_p20_n11_ok)) (Cover.check_split (graph6_3_p12_n19_ok) (graph6_3_p28_n3_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_3_p2_n29_ok) (graph6_3_p18_n13_ok)) (Cover.check_split (graph6_3_p10_n21_ok) (graph6_3_p26_n5_ok))) (Cover.check_split (Cover.check_split (graph6_3_p6_n25_ok) (graph6_3_p22_n9_ok)) (Cover.check_split (graph6_3_p14_n17_ok) (graph6_3_p30_n1_ok))))) (Cover.check_split (Cover.check_split (Cover.check_split (Cover.check_split (graph6_3_p1_n30_ok) (graph6_3_p17_n14_ok)) (Cover.check_split (graph6_3_p9_n22_ok) (graph6_3_p25_n6_ok))) (Cover.check_split (Cover.check_split (graph6_3_p5_n26_ok) (graph6_3_p21_n10_ok)) (Cover.check_split (graph6_3_p13_n18_ok) (graph6_3_p29_n2_ok)))) (Cover.check_split (Cover.check_split (Cover.check_split (graph6_3_p3_n28_ok) (graph6_3_p19_n12_ok)) (Cover.check_split (graph6_3_p11_n20_ok) (graph6_3_p27_n4_ok))) (Cover.check_split (Cover.check_split (graph6_3_p7_n24_ok) (graph6_3_p23_n8_ok)) (Cover.check_split (graph6_3_p15_n16_ok) (graph6_3_p31_n0_ok)))))
theorem graph6_3_check : ∀ x : Fin 32768, verifyGraph 6 layout6_3 x.val = true :=
  graph_coverage layout6_3 graph6_3_cover graph6_3_cover_ok

end FractionalDeficit.FiniteCore
