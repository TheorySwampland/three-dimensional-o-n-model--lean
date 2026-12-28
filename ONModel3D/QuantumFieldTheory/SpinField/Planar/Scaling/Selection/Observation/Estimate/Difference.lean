module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivative

/-! A symmetric one-cell difference has a quadratic error after evaluation
against an arbitrary slot of the lattice moments. The derivatives needed
for the estimate act only on the Schwartz test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian QFTInfra.Foundation OrderedPhase Set MeasureTheory
open Wick (axisDerivative)

def shift (i : Fin 3) (g : RealTest) (t : ℝ) : RealTest :=
  Wick.shifted (t • Newton.axis i) g

theorem shift_apply (i : Fin 3) (g : RealTest) (t : ℝ) (x : Point 2) :
    shift i g t x = g (x + t • (Pi.single i 1 : Point 2)) := by
  rw [shift, Wick.shifted_apply]
  rfl

theorem shift_zero (i : Fin 3) (g : RealTest) : shift i g 0 = g := by
  ext x
  rw [shift_apply, zero_smul, add_zero]

theorem continuous_shift (i : Fin 3) (g : RealTest) : Continuous (shift i g) :=
  (Wick.continuous_shifted g).comp (continuous_id.smul continuous_const)

theorem hasDerivAt_shift (L : RealTest →L[ℝ] ℝ) (i : Fin 3) (g : RealTest) (t : ℝ) :
    HasDerivAt (fun s => L (shift i g s)) (L (shift i (axisDerivative i g) t)) t := by
  have hs : HasDerivAt (fun s : ℝ => s • Newton.axis i) (Newton.axis i) t := by
    simpa using (hasDerivAt_id' t).smul_const (Newton.axis i)
  have h := (Wick.smooth_shifted L g).differentiable (by norm_num) (t • Newton.axis i)
  exact (h.hasFDerivAt.comp_hasDerivAt t hs).congr_deriv
    (congrFun (Wick.slope_shifted L g i) (t • Newton.axis i))

def central (a : Spacing) (i : Fin 3) (g : RealTest) : RealTest :=
  (2 * a.val)⁻¹ • (shift i g a.val - shift i g (-a.val))

private theorem from_zero {A B : ℝ → ℝ} {a C : ℝ} (h : ∀ s, HasDerivAt A (B s) s)
    (h0 : A 0 = 0) (hc : 0 ≤ C) (hb : ∀ s ∈ Icc 0 a, |B s| ≤ C) :
    ∀ s ∈ Icc 0 a, |A s| ≤ C * a := by
  intro s hs
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := a)
    (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (hb x (Ico_subset_Icc_self hx))) s hs
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hs.2 hc)

private theorem central_bound (L : RealTest →L[ℝ] ℝ) (i : Fin 3) (g : RealTest)
    (a : Spacing) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t ∈ Icc (-a.val) a.val,
      |L (shift i (axisDerivative i (axisDerivative i (axisDerivative i g))) t)| ≤ C) :
    |L (central a i g) - L (axisDerivative i g)| ≤ C * a.val ^ 2 := by
  let F (q : RealTest) (t : ℝ) := L (shift i q t)
  let D := axisDerivative i
  have hd (q : RealTest) (t : ℝ) : HasDerivAt (F q) (F (D q) t) t :=
    hasDerivAt_shift L i q t
  have hd' (q : RealTest) (t : ℝ) :
      HasDerivAt (fun s => F q (-s)) (-F (D q) (-t)) t := by
    exact ((hd q (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
  have ho (q : RealTest) (t : ℝ) : HasDerivAt (fun s => F q s - F q (-s))
      (F (D q) t + F (D q) (-t)) t :=
    ((hd q t).sub (hd' q t)).congr_deriv (sub_neg_eq_add _ _)
  have ha : 0 < a.val := a.property
  have h2 := from_zero (a := a.val) (ho (D (D g))) (by simp) (mul_nonneg (by norm_num) hc :
      0 ≤ 2 * C) (fun s hs => (abs_add_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (h s ⟨(neg_nonpos.mpr ha.le).trans hs.1, hs.2⟩)
          (h (-s) ⟨neg_le_neg hs.2, (neg_nonpos.mpr hs.1).trans ha.le⟩)))
  have h1d (t : ℝ) :
      HasDerivAt (fun s => F (D g) s + F (D g) (-s) - 2 * F (D g) 0)
        (F (D (D g)) t - F (D (D g)) (-t)) t :=
    (((hd (D g) t).add (hd' (D g) t)).sub_const _).congr_deriv (by ring)
  have h1 := from_zero h1d (by simp [two_mul]) (by positivity) h2
  have h0d (t : ℝ) :
      HasDerivAt (fun s => F g s - F g (-s) - 2 * F (D g) 0 * s)
        (F (D g) t + F (D g) (-t) - 2 * F (D g) 0) t :=
    ((ho g t).sub ((hasDerivAt_id' t).const_mul (2 * F (D g) 0))).congr_deriv (by ring)
  have h0 := from_zero h0d (by simp) (by positivity) h1 a.val (right_mem_Icc.mpr ha.le)
  rw [central, map_smul, smul_eq_mul, map_sub]
  have hz : L (axisDerivative i g) = F (D g) 0 := by simp [F, D, shift_zero]
  rw [hz, show (2 * a.val)⁻¹ * (F g a.val - F g (-a.val)) - F (D g) 0 =
    (F g a.val - F g (-a.val) - 2 * F (D g) 0 * a.val) / (2 * a.val) by
      field_simp, abs_div, abs_of_pos (show 0 < 2 * a.val by positivity),
    div_le_iff₀ (by positivity)]
  exact h0.trans_eq (by ring)

theorem central_error {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (j : Fin n)
    (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (g : RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Spacing, a.val ≤ 1 →
      |slot l f j hν a (central a i g) - slot l f j hν a (axisDerivative i g)| ≤ C * a.val ^ 2 := by
  obtain ⟨B, hb, -, h⟩ := slot_bound l f j hν
  let g₃ := axisDerivative i (axisDerivative i (axisDerivative i g))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hb.comp (continuous_shift i g₃)).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun a ha =>
    central_bound _ _ _ _ ((norm_nonneg _).trans (hC 0 (by simp))) ?_⟩
  intro t ht
  have ht' := hC t ⟨(neg_le_neg ha).trans ht.1, ht.2.trans ha⟩
  rw [Real.norm_eq_abs] at ht'
  exact (h a (shift i g₃ t)).trans ((le_abs_self _).trans ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
