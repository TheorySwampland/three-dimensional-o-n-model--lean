module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Formula

/-! The moments of a signed magnetic window with at most two double windows. For positive coefficients they follow from the chain expansion of the normalised window. Both sides are polynomials along a line of coefficients, so the same formulas hold for all real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] {ι : Type} {U : Ultrafilter ι}
  {A : ι → Trial J} {a b : J} {t : P → ℝ} {m R : ℝ} {k : ℕ} {V X Y T : P → P → ℝ}

omit [Fintype J] [DecidableEq J] in
theorem quad_limit {s : ∀ i, Windows (A i) P} {S : Finset J}
    (hV : ∀ p q, Tendsto (fun i => (s i).form S p q) U (𝓝 (V p q))) (t : P → ℝ) :
    Tendsto (fun i => quad ((s i).form S) t) U (𝓝 (quad V t)) :=
  tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => (hV p q).const_mul _

/-- The normalised experiment for a combination with coefficients bounded below. -/
def tuned (s : ∀ i, Windows (A i) P) (hm : 0 < m) (ht : ∀ p, m ≤ t p) (i : ι) : Trial J :=
  retune (A i) ((s i).unitBlend t) ((s i).unitBlend_nonneg fun p => hm.le.trans (ht p))
    ((s i).unitBlend_unit hm ht)

theorem tuned_sequence (h : Sequence A U) (s : ∀ i, Windows (A i) P) (hm : 0 < m)
    (ht : ∀ p, m ≤ t p) : Sequence (tuned s hm ht) U := by
  have hM (p : P) : t p ≤ ∑ q, |t q| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun q => |t q|) (fun q _ => abs_nonneg _) (Finset.mem_univ p))
  exact sequence_retune h _ _ _ (C := m⁻¹ * ∑ q, |t q|) (by positivity)
    fun i => (s i).unitBlend_le hm ht hM

omit [Fintype J] [DecidableEq J] in
theorem tuned_moment (s : ∀ i, Windows (A i) P) (hm : 0 < m) (ht : ∀ p, m ≤ t p) (i : ι)
    (S : Finset J) : (tuned s hm ht i).moment 1 S =
      quad ((s i).form S) t / quad ((s i).form ∅) t := by
  have h₀ (p : P) : 0 ≤ t p := hm.le.trans (ht p)
  have hv := (s i).variance_blend h₀
  have hp : 0 ≤ quad ((s i).form ∅) t := hv ▸ variance_nonneg _ ((s i).blend_nonneg h₀) _
  have hb : (s i).unitBlend t = (s i).blend
      (fun p => (Real.sqrt (quad ((s i).form ∅) t))⁻¹ * t p) := by
    funext x
    rw [Windows.unitBlend,hv,Pi.smul_apply,smul_eq_mul,Windows.blend_apply,Windows.blend_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (mul_assoc ..).symm
  change (∫ r, (A i).product S r ∂Marks.ensemble (A i).graph ((s i).unitBlend t) 1) = _
  rw [hb,(s i).form_blend (fun p => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (h₀ p)),
    quad_smul,inv_pow,Real.sq_sqrt hp,div_eq_inv_mul]

theorem tuned_joint (s : ∀ i, Windows (A i) P) (hm : 0 < m) (ht : ∀ p, m ≤ t p) (i : ι)
    (S : Finset J) (k : ℕ) : Panel.mixed (A i).graph ((s i).blend t) k (A i).W S 1 =
      quad ((s i).form ∅) t ^ k * (tuned s hm ht i).joint k S 1 := by
  have h₀ (p : P) : 0 ≤ t p := hm.le.trans (ht p)
  have hv := (s i).variance_blend h₀
  have hp : 0 < quad ((s i).form ∅) t :=
    hv ▸ (sq_pos_of_pos hm).trans_le ((s i).variance_lower hm.le ht)
  change _ = _ * Panel.mixed (A i).graph ((s i).unitBlend t) k (A i).W S 1
  rw [Windows.unitBlend,hv,mixed_smul,inv_pow,pow_mul,Real.sq_sqrt hp.le,← mul_assoc,
    mul_inv_cancel₀ (pow_pos hp k).ne',one_mul]

/-- Limits of the vacuum pair and of the bridge integrals between the parts. -/
structure Reads (U : Ultrafilter ι) (s : ∀ i, Windows (A i) P) (a b : J) (R : ℝ)
    (V X Y T : P → P → ℝ) : Prop where
  vacuum : Tendsto (fun i => (A i).read {a,b} 1) U (𝓝 R)
  plain : ∀ p q, Tendsto (fun i => (s i).form ∅ p q) U (𝓝 (V p q))
  left : ∀ p q, Tendsto (fun i => (s i).form {a} p q) U (𝓝 (X p q))
  right : ∀ p q, Tendsto (fun i => (s i).form {b} p q) U (𝓝 (Y p q))
  both : ∀ p q, Tendsto (fun i => (s i).form {a,b} p q) U (𝓝 (T p q))

section Positive
variable {s : ∀ i, Windows (A i) P} (h : Sequence A U) (hr : Reads U s a b R V X Y T)
  (hm : 0 < m) (ht : ∀ p, m ≤ t p)
include h hr hm ht

omit h in
theorem quad_pos : 0 < quad V t := by
  refine (sq_pos_of_pos hm).trans_le (ge_of_tendsto (quad_limit hr.plain t) (.of_forall fun i => ?_))
  rw [← (s i).variance_blend fun p => hm.le.trans (ht p)]
  exact (s i).variance_lower hm.le ht

theorem positive_none (k : ℕ) :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend t) k (A i).W ∅ 1) U
      (𝓝 (quad V t ^ k)) := by
  have hl := ((quad_limit hr.plain t).pow k).mul (no_mark (tuned_sequence h s hm ht) k)
  rw [mul_one] at hl
  exact hl.congr fun i => (tuned_joint s hm ht i ∅ k).symm

theorem positive_left (k : ℕ) :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend t) k (A i).W {a} 1) U
      (𝓝 (single k (quad V t) (quad X t))) := by
  have hv := quad_pos hr hm ht
  have hx : Tendsto (fun i => (tuned s hm ht i).moment 1 {a}) U (𝓝 (quad X t / quad V t)) :=
    ((quad_limit hr.left t).div (quad_limit hr.plain t) hv.ne').congr
      fun i => (tuned_moment s hm ht i {a}).symm
  have hl := ((quad_limit hr.plain t).pow k).mul (one_mark (tuned_sequence h s hm ht) hx k)
  rw [show quad V t ^ k * (k * (quad X t / quad V t)) = single k (quad V t) (quad X t) by
    rcases k with _ | k
    · simp [single]
    rw [single,Nat.add_sub_cancel,pow_succ]
    field_simp] at hl
  exact hl.congr fun i => (tuned_joint s hm ht i {a} k).symm

theorem positive_both (hab : a ≠ b) (k : ℕ) :
    Tendsto (fun i => Panel.mixed (A i).graph ((s i).blend t) k (A i).W {a,b} 1) U
      (𝓝 (double R k (quad V t) (quad X t) (quad Y t) (quad T t))) := by
  have hv := quad_pos hr hm ht
  have hq {S : Finset J} {Q : P → P → ℝ}
      (hQ : ∀ p q, Tendsto (fun i => (s i).form S p q) U (𝓝 (Q p q))) :
      Tendsto (fun i => (tuned s hm ht i).moment 1 S) U (𝓝 (quad Q t / quad V t)) :=
    ((quad_limit hQ t).div (quad_limit hr.plain t) hv.ne').congr
      fun i => (tuned_moment s hm ht i S).symm
  have hl := ((quad_limit hr.plain t).pow k).mul (two_marks (tuned_sequence h s hm ht) hab
    hr.vacuum (hq hr.left) (hq hr.right) (hq hr.both) k)
  rw [show quad V t ^ k * (R + k * (quad T t / quad V t) + k * (k-1) *
      (quad X t / quad V t * (quad Y t / quad V t))) =
      double R k (quad V t) (quad X t) (quad Y t) (quad T t) by
    rcases k with _ | _ | k
    · simp [double]
    · simp [double]
      field_simp
    rw [double,show k+1+1-1 = k+1 by omega,show k+1+1-2 = k by omega,pow_succ,pow_succ]
    field_simp] at hl
  exact hl.congr fun i => (tuned_joint s hm ht i {a,b} k).symm
end Positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
