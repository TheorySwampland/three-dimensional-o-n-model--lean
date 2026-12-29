module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Reset
public import UniqueCFT.Entropy.PlaneRestriction
import Mathlib.Tactic.Positivity

/-! A tail reset for a finite pair of plane regions. The enclosing
volume keeps its full exterior precision throughout the comparison. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Matrix MeasureTheory UniqueCFT.Entropy
open UniqueCFT.Entropy.Mutual
open scoped Kronecker

local notation "Digit" => Plane.Bit

variable {s t s₀ t₀ F : Finset Digit}

private def fullRow (hd : Disjoint s t) (hs : s₀ ⊆ s) (ht : t₀ ⊆ t) (hF : s ∪ t ⊆ F)
    (x : (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) × (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀)))
    (z : UniqueCFT.Entropy.Pattern (F \ (s ∪ t))) : UniqueCFT.Entropy.Pattern F :=
  (subsetSplit hF).symm ((split hd rfl).symm ((subsetSplit hs).symm (x.1.1,x.2.1),
    (subsetSplit ht).symm (x.1.2,x.2.2)),z)

private theorem fullRow_agree (hd : Disjoint s t) (hs : s₀ ⊆ s) (ht : t₀ ⊆ t)
    (hF : s ∪ t ⊆ F) (x : UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀)
    (b b' : UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀)) (z : UniqueCFT.Entropy.Pattern (F \ (s ∪ t)))
    (i : F) (hi : i.1 ∉ (s \ s₀) ∪ (t \ t₀)) :
    fullRow hd hs ht hF (x,b) z i = fullRow hd hs ht hF (x,b') z i := by
  by_cases h : i.1 ∈ s ∪ t
  · by_cases hs' : i.1 ∈ s
    · have hs₀ : i.1 ∈ s₀ := by
        by_contra hm
        exact hi (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs',hm⟩))
      simp [fullRow, subsetSplit, split, hs', hs₀]
    · have ht' := (Finset.mem_union.mp h).resolve_left hs'
      have ht₀ : i.1 ∈ t₀ := by
        by_contra hm
        exact hi (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht',hm⟩))
      simp [fullRow, subsetSplit, split, hs', ht₀]
  · have h' : ¬(i.1 ∈ s ∨ i.1 ∈ t) := fun hu => h (Finset.mem_union.mpr hu)
    simp [fullRow, subsetSplit, split, h']

theorem reset_finiteJoint {μ : ProbabilityMeasure (Digit → Bool)}
    (hd : Disjoint s t) (hs : s₀ ⊆ s) (ht : t₀ ⊆ t) (hF : s ∪ t ⊆ F)
    (d : Digit → ℝ) (hn : ∀ i ∈ (s \ s₀) ∪ (t \ t₀), 0 ≤ d i)
    (hp : ∀ i ∈ (s \ s₀) ∪ (t \ t₀), Plane.Bit.Pair μ i (d i)) :
    let e := regroup (subsetSplit hs) (subsetSplit ht)
    let ρ := finiteJoint μ F hd
    Close (8 * ∑ i ∈ (s \ s₀) ∪ (t \ t₀), d i) ρ
      (Matrix.reindex e.symm e.symm
        ((resetUniform (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀))).map
          (Matrix.reindex e e ρ))) := by
  intro e ρ
  let T := (s \ s₀) ∪ (t \ t₀)
  let q : Matrix ((UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) × (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀)))
      (UniqueCFT.Entropy.Pattern (F \ (s ∪ t))) ℝ :=
    .of fun x z => μ.toMeasure.real (cylinder (fullRow hd hs ht hF x z))
  have hq (x) (z) : 0 ≤ q x z := measureReal_nonneg
  have he (x : (UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) × (UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀))) :
      (split hd rfl).symm (e.symm x) =
        (split hd rfl).symm ((subsetSplit hs).symm (x.1.1,x.2.1),
          (subsetSplit ht).symm (x.1.2,x.2.2)) := rfl
  have hfr (x) (z) : cylinder (fullRow hd hs ht hF x z) =
      cylinder ((split hd rfl).symm (e.symm x)) ∩ cylinder z := by
    unfold fullRow
    rw [← he x]
    exact cylinder_split_symm disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hF) _ _
  have hG : q.map Real.sqrt * (q.map Real.sqrt)ᵀ = Matrix.reindex e e ρ := by
    ext x y
    simp only [ρ, finiteJoint, reindex_apply, Matrix.submatrix_apply, reduction_apply, Matrix.mul_apply,
      transpose_apply, map_apply, q, of_apply, hfr]
  have hg := congrArg Matrix.trace hG
  rw [trace_reindex, trace_finiteJoint] at hg
  have hq₁ : ∑ z, ∑ x, q x z = 1 := by
    rw [Finset.sum_comm]
    simpa only [trace, diag_apply, Matrix.mul_apply, transpose_apply, map_apply,
      Real.mul_self_sqrt (hq _ _)] using hg
  have hTF : T ⊆ F := (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset).trans hF
  have hratio (x : UniqueCFT.Entropy.Pattern s₀ × UniqueCFT.Entropy.Pattern t₀) (z : UniqueCFT.Entropy.Pattern (F \ (s ∪ t)))
      (b b' : UniqueCFT.Entropy.Pattern (s \ s₀) × UniqueCFT.Entropy.Pattern (t \ t₀)) :
      q (x,b) z ≤ Real.exp (2 * ∑ i ∈ T, d i) * q (x,b') z :=
    pattern_ratio hTF d hn hp _ _ (fullRow_agree hd hs ht hF x b b' z)
  have h := close_reset (Finset.sum_nonneg fun i hi => hn i hi) hq hq₁ hratio
  rw [hG] at h
  have hh := h.map (show 0 ≤ 8 * ∑ i ∈ T, d i from
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => hn i hi)) (ofEquiv e.symm)
  simp only [map_ofEquiv] at hh
  have he' : Matrix.reindex e.symm e.symm (Matrix.reindex e e ρ) = ρ := by
    ext i j
    simp [Matrix.reindex_apply]
  rwa [he'] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
