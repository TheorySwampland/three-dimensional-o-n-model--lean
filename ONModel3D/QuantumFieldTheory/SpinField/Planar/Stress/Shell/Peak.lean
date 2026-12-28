module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition

/-!
# Selecting a normalized maximum of the free prediction

If no uniform power comparison holds, taking a maximum on the full
interval produces a local reading with unit prediction. At each fixed
proportion of that scale the mirror then has arbitrarily small norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
open scoped Topology


open Construction (PredictionComparison)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : ℝ}

/-- The two bounds use the same support radius and the same endpoint. -/
structure Peak (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : ℝ)
    (K n r : ℕ) (X : Observable) : Prop where
  localBound : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  pos : 0 < r
  large : K * r ≤ n
  unit : prediction X n = 1
  envelope : ∀ h, r ≤ h → h ≤ n → (h : ℝ) ^ p * prediction X h ≤ (n : ℝ) ^ p
  small : ∀ h, 2 * r ≤ h → h ≤ n →
    K * ((h : ℝ) ^ p * mirror ν X h) ≤ (n : ℝ) ^ p

/-- The constant controlling the comparison across nested free boxes
ensures the maximizing radius is far from the initial support. -/
theorem peak_of_failure (hp : 0 ≤ p) (hcomp : PredictionComparison IsBoundedObservable)
    (hfail : ¬ ∃ C : ℝ, 0 < C ∧ Transfers ν p C) {K : ℕ} (hK : 0 < K) :
    ∃ n r X, Peak ν p K n r X := by
  obtain ⟨D, hD, hd⟩ := hcomp
  let C := max (D * (K : ℝ) ^ p) (K : ℝ)
  have hC : 0 < C := lt_of_lt_of_le (Nat.cast_pos.mpr hK) (le_max_right _ _)
  have hbad : ¬ Transfers ν p C := fun h => hfail ⟨C, hC, h⟩
  unfold Transfers at hbad
  rw [not_eventually] at hbad
  obtain ⟨r, hr, hdr, hr'⟩ := (hbad.and_eventually (hd.and (eventually_gt_atTop 0))).exists
  push Not at hr
  obtain ⟨L, hL, X, hX, hs, A, hA, ht, hlt⟩ := hr
  have hrL : r ≤ L := by omega
  obtain ⟨n, hn, hm⟩ := Finset.exists_max_image (Finset.Icc r L)
    (fun t : ℕ => (t : ℝ) ^ p * prediction X t) ⟨L, Finset.mem_Icc.mpr ⟨hrL, le_rfl⟩⟩
  obtain ⟨hrn, hnL⟩ := Finset.mem_Icc.mp hn
  have hb := hlt.trans_le (hm L (Finset.mem_Icc.mpr ⟨hrL, le_rfl⟩))
  have hz := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) p) (prediction_nonneg X r)
  have hnum : 0 < prediction X n := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hC.le (add_nonneg hz hA)) hb)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hlarge : K * r ≤ n := by
    by_contra! hnr
    have hpw := Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ K * (r : ℝ) by exact_mod_cast hnr.le) hp
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hpw
    apply hb.not_ge
    calc
      _ ≤ (K : ℝ) ^ p * (r : ℝ) ^ p * (D * prediction X r) :=
        mul_le_mul hpw (hdr X hX hs n hrn) hnum.le (by positivity)
      _ = D * (K : ℝ) ^ p * ((r : ℝ) ^ p * prediction X r) := by ring
      _ ≤ C * ((r : ℝ) ^ p * prediction X r + A) :=
        mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hA) hz hC.le
  let a := (prediction X n)⁻¹
  refine ⟨n, r, a • X, hX.smul a, ?_, hr', hlarge, ?_, ?_, ?_⟩
  · intro σ τ he
    exact congrArg (a * ·) (hs he)
  · rw [prediction_smul, abs_of_pos (inv_pos.mpr hnum), inv_mul_cancel₀ hnum.ne']
  · intro t hrt htn
    rw [prediction_smul, abs_of_pos (inv_pos.mpr hnum), ← div_eq_inv_mul, ← mul_div_assoc,
      div_le_iff₀ hnum]
    exact hm t (Finset.mem_Icc.mpr ⟨hrt, htn.trans hnL⟩)
  · intro t hrt htn
    rw [mirror_smul, abs_of_pos (inv_pos.mpr hnum), ← div_eq_inv_mul, ← mul_div_assoc,
      ← mul_div_assoc, div_le_iff₀ hnum]
    exact (mul_le_mul_of_nonneg_left (ht t hrt (htn.trans hnL))
      (Nat.cast_nonneg K)).trans ((mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hz)
        hA hC.le).trans hb.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
