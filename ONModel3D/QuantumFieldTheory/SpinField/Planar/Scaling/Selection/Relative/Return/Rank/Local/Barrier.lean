module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut

/-! The finite-volume Markov cut keeps the true pins in the inner
cube and moves all other observed spins through its exterior wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Window.Ramp
open Stress.Fixed.Construction.Displacement.Report
open LayerBridge.Surface (InRegion)

variable {η : Channel.State} {U T J P Q : Finset Site}

theorem true_cost (hη : InRegion betaChi U η) (X : ℝ)
    (hJ : J ⊆ U) (hP : P ⊆ U) (hQ : Q ⊆ U) :
    cmi (Shell.H η X U) (truth P) (truth J) (truth Q) = Layer.cmi η J P Q := by
  simp only [cmi, ← truth_union]
  rw [Shell.spin_entropy hη X (union_subset hP hJ),
    Shell.spin_entropy hη X (union_subset hJ hQ), Shell.spin_entropy hη X hJ,
    Shell.spin_entropy hη X (union_subset (union_subset hP hJ) hQ)]
  simp only [Layer.cmi, union_comm P J]
  ring

theorem white_true_cost (hη : InRegion betaChi U η) (X : ℝ)
    (hJ : J ⊆ U) (hP : P ⊆ U) (hQ : Q ⊆ U) :
    cmi (White.H η X) (truth P) (truth J) (truth Q) = Layer.cmi η J P Q := by
  have h (K : Finset Site) (hK : K ⊆ U) :
      Shell.H η X U (truth K) = White.H η X (truth K) :=
    Shell.H_of_subset η X (by rw [sites_truth]; exact hK)
  have e := true_cost hη X hJ hP hQ
  simp only [cmi, ← truth_union] at e
  rw [h _ (union_subset hP hJ), h _ (union_subset hJ hQ), h _ hJ,
    h _ (union_subset (union_subset hP hJ) hQ)] at e
  simpa only [cmi, truth_union] using e

theorem through_wall (hη : InRegion betaChi U η) (hT : neighborhood T ⊆ U)
    (hJ : J ⊆ U) (hP : P ⊆ T) (hQ : Q ⊆ U) (hOut : Disjoint T Q) :
    Layer.cmi η J P Q ≤ Layer.cmi η (J ∩ T) P (neighborhood T \ T) := by
  let W := neighborhood T \ T
  let A := J ∩ T
  let B := J \ T
  have hu : T ⊆ U := (subset_neighborhood T).trans hT
  have hw : W ⊆ U := sdiff_subset.trans hT
  have ha : A ⊆ U := inter_subset_left.trans hJ
  have hb : B ⊆ U := sdiff_subset.trans hJ
  have hBT : Disjoint T (B ∪ Q) := disjoint_union_right.mpr ⟨disjoint_sdiff, hOut⟩
  have hNT : neighborhood T ⊆ W ∪ T := by
    change neighborhood T ⊆ (neighborhood T \ T) ∪ T
    rw [sdiff_union_of_subset (subset_neighborhood T)]
  have hcut := Shell.frozen hη 1 hu hw hP (union_subset hb hQ) hBT hNT
    (D := truth A) (by rwa [sites_truth])
  have hs := Shell.submodular (hη U (Subset.refl _)).window 1
  have h₀ : cmi (Shell.H η 1 U) (truth P)
      (truth A ∪ truth W) (truth B ∪ truth Q) = 0 := by
    rw [union_comm (truth A), ← truth_union B Q]
    exact le_antisymm hcut (hs.cmi_nonneg_of_disjoint (truth_disjoint (hBT.mono_left hP)))
  have e := process hs (truth_disjoint (disjoint_sdiff.mono_left hP : Disjoint P W))
    (truth_disjoint ((disjoint_sdiff : Disjoint T B).mono_left hP)) h₀
  have hAB : A ∪ B = J := by
    change J ∩ T ∪ (J \ T) = J
    rw [union_comm]
    exact sdiff_union_inter _ _
  rw [← truth_union, hAB, true_cost hη 1 hJ (hP.trans hu) hQ,
    true_cost hη 1 ha (hP.trans hu) hw] at e
  exact e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
