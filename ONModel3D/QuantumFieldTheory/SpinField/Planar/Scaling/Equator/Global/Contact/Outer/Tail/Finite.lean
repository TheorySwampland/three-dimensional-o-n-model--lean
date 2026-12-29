module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Bound
public import UniqueCFT.Entropy.Pinned.Measurement
import Mathlib.Tactic.Tauto

/-! # The two-ring average of a finite square-root state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail

open Matrix MeasureTheory UniqueCFT.Entropy

variable {ι : Type*} [DecidableEq ι] {R A B Z W C : Finset ι}
    (ν : ProbabilityMeasure (ι → Bool))

def ringWeight (h : Disjoint Z W) (i : UniqueCFT.Entropy.Pattern Z) (j : UniqueCFT.Entropy.Pattern W) : ℝ :=
  UniqueCFT.Entropy.weight ν ((split h rfl).symm (i, j))

private theorem branch_sum (h : Disjoint Z W) (hC : Z ∪ W = C) (hW : W ⊆ R)
    (hA : A ⊆ R \ C) (i : UniqueCFT.Entropy.Pattern Z) :
    (∑ j : UniqueCFT.Entropy.Pattern W, UniqueCFT.Entropy.weight ν ((split h hC).symm (i, j)) •
      reduction (PinnedLaw ν ((split h hC).symm (i, j))) A ((R \ C) \ A)) =
      UniqueCFT.Entropy.weight ν i • Pinned.branch ν R A i := by
  have he : (R \ Z) \ W = R \ C := by
    rw [← hC]
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hs : W ⊆ R \ Z := Finset.subset_sdiff.mpr ⟨hW, h.symm⟩
  have hA' : A ⊆ (R \ Z) \ W := he ▸ hA
  rw [← he]
  simp_rw [weight_split ν h hC, ← pinned_pinned ν h hC, mul_smul, ← Finset.smul_sum]
  change UniqueCFT.Entropy.weight ν i •
    (∑ j : UniqueCFT.Entropy.Pattern W, UniqueCFT.Entropy.weight (PinnedLaw ν i) j •
      Pinned.branch (PinnedLaw ν i) (R \ Z) A j) = _
  rw [Pinned.average_branch (PinnedLaw ν i) hs hA']
  rfl

theorem finite {p KA KB KD : ℝ} (hp : 0 ≤ p) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD)
    (h : Disjoint Z W) (hZ : Z ⊆ R) (hW : W ⊆ R)
    (hAB : Disjoint A B) (hR : A ∪ B ⊆ R \ (Z ∪ W))
    (hleft : ∀ L : ℝ, 1 ≤ L → (∑ i : UniqueCFT.Entropy.Pattern Z, UniqueCFT.Entropy.weight ν i *
      Spectrum.loss (Pinned.branch ν R A i) (reduction_posSemidef _ _ _) L) ≤ KA / L^p)
    (hright : ∀ L : ℝ, 1 ≤ L → (∑ j : UniqueCFT.Entropy.Pattern W, UniqueCFT.Entropy.weight ν j *
      Spectrum.loss (Pinned.branch ν R B j) (reduction_posSemidef _ _ _) L) ≤ KB / L^p)
    (hbad : ∀ L : ℝ, 1 ≤ L → badMass (ringWeight ν h) (UniqueCFT.Entropy.weight ν) (UniqueCFT.Entropy.weight ν) L ≤ KD / L^p) :
    Soft (Mutual.finiteJoint ν R hAB) (Mutual.product (Mutual.finiteJoint ν R hAB))
      ((1 + (2 * (KA + KB) + KD)) * (4 : ℝ)^p) p := by
  let D := fun i : UniqueCFT.Entropy.Pattern Z => fun j : UniqueCFT.Entropy.Pattern W =>
    Mutual.finiteJoint (PinnedLaw ν ((split h rfl).symm (i, j))) (R \ (Z ∪ W)) hAB
  have hmix : Mutual.finiteJoint ν R hAB = ∑ i, ∑ j, ringWeight ν h i j • D i j := by
    ext x y
    have he (S : Matrix (UniqueCFT.Entropy.Pattern (A ∪ B)) (UniqueCFT.Entropy.Pattern (A ∪ B)) ℝ) :
        (Matrix.reindex (split hAB rfl) (split hAB rfl) S) x y =
          S ((split hAB rfl).symm x) ((split hAB rfl).symm y) := rfl
    have ha := congrArg (fun S : Matrix (UniqueCFT.Entropy.Pattern (A ∪ B)) (UniqueCFT.Entropy.Pattern (A ∪ B)) ℝ =>
      S ((split hAB rfl).symm x) ((split hAB rfl).symm y))
        (Pinned.average_branch ν (Finset.union_subset hZ hW) hR)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at ha
    rw [Mutual.finiteJoint, he, ← ha, ← (split h rfl).symm.sum_comp, Fintype.sum_prod_type]
    simp only [D, ringWeight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Mutual.finiteJoint, he]
    rfl
  have hL (i : UniqueCFT.Entropy.Pattern Z) : (∑ j, ringWeight ν h i j • traceRight (D i j)) =
      UniqueCFT.Entropy.weight ν i • Pinned.branch ν R A i := by
    simp_rw [D, Mutual.traceRight_finiteJoint _ _ hAB hR]
    exact branch_sum ν h rfl hW (Finset.subset_union_left.trans hR) i
  have hT (j : UniqueCFT.Entropy.Pattern W) : (∑ i, ringWeight ν h i j • traceLeft (D i j)) =
      UniqueCFT.Entropy.weight ν j • Pinned.branch ν R B j := by
    simp_rw [D, Mutual.traceLeft_finiteJoint _ _ hAB hR, ringWeight, ← split_symm_swap h rfl]
    exact branch_sum ν h.symm (Finset.union_comm W Z) hZ (Finset.subset_union_right.trans hR) j
  exact soft hp hKA hKB hKD (Mutual.finiteJoint_posSemidef _ _ _) (Mutual.trace_finiteJoint _ _ _)
    (fun _ _ => weight_nonneg _ _) (weight_nonneg ν) (weight_nonneg ν)
    (fun _ _ => Mutual.finiteJoint_posSemidef _ _ _) (fun _ _ => Mutual.trace_finiteJoint _ _ _)
    (fun _ => reduction_posSemidef _ _ _) (fun _ => reduction_posSemidef _ _ _) hmix hL hT
    hleft hright hbad

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail
end
