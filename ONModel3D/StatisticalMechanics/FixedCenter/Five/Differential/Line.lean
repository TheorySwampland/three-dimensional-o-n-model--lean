module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Look
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Pair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! The one-dimensional ratio bound in the normalized coordinate of a
single conditional split. The factors `d i` cancel in the diagonal derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set Transport Slope
open Split (Box Weight law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {p : (ι → ℝ) → ℝ} {T : (ι → ℝ) → (ι → ℝ)} {h C L H : ℝ}
local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

theorem measurable_diag (T : E → E) (i : ι) : Measurable fun x => jac T x i i :=
  (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (measurable_jac T))

theorem line_hasDerivAt (hd : Box d) (i : ι) (x : E) (t : ℝ)
    (ht : DifferentiableAt ℝ T (line d x i t)) :
    HasDerivAt (fun u => T (line d x i u) i / d i) (jac T (line d x i t) i i) t := by
  have h := coordinate_derivative ht i
  simp only [line, Function.update_idem, Function.update_self] at h
  have h1 := (h.comp t ((hasDerivAt_id' t).const_mul (d i))).div_const (d i)
  have := hd.pos i
  exact h1.congr_deriv (by unfold line; field_simp)

theorem ae_line_derivative (hd : Box d) (hp : Weight d p) (i : ι)
    (ht : ∀ᵐ w ∂law d p, DifferentiableAt ℝ T w) :
    ∀ᵐ x ∂law d p, ∀ᵐ t ∂volume.restrict U, HasDerivAt
      (fun u => T (line d x i u) i / d i) (jac T (line d x i t) i i) t := by
  have hμ := hp.hasDensity hd
  refine hμ.absolutelyContinuous_restrict.ae_le ?_
  filter_upwards [ae_line hd.pos i ((hμ.restrict_absolutelyContinuous measurableSet_Icc).ae_le ht)]
    with x hx
  exact hx.mono fun t ht => line_hasDerivAt hd i x t ht

theorem line_ratio (hd : Box d) (hp : Weight d p) (hT : Endpoint (Icc 0 d) T)
    (hh : 0 < h) (i : ι) {x : E} (hx : x ∈ Icc 0 d)
    (ht : ∀ᵐ t ∂volume.restrict U, HasDerivAt
      (fun u => T (line d x i u) i / d i) (jac T (line d x i t) i i) t)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hb : ∀ v ∈ U, ∀ w ∈ U, density d p x i v ≤ C * (density d p x i w + L * v + H)) :
    look d p x i (fun w => small h (w i) (T w i)) ≤
      4 * C * look d p x i (fun w => shortfall h (w i) (jac T w i i)) +
        C * (L * (min 1 (h / d i)) ^ 2 + H) := by
  let r := min 1 (h / d i)
  let τ (t : ℝ) := T (line d x i t) i / d i
  let D (t : ℝ) := jac T (line d x i t) i i
  have hi := hd.pos i
  have hr : r ∈ U := ⟨le_min zero_le_one (div_nonneg hh.le hi.le), min_le_left _ _⟩
  have hτ : Measurable τ := ((measurable_pi_apply i).comp
    (hT.measurable.comp (line_cont d x i).measurable)).div_const _
  have hD : Measurable D := (measurable_diag T i).comp (line_cont d x i).measurable
  have hm : MonotoneOn τ U := by
    intro a ha b hb hab
    refine div_le_div_of_nonneg_right (hT.mono _ (line_mem hd hx i ha) _
      (line_mem hd hx i hb) i (fun j hj => ?_) ?_) hi.le
    · rw [line_other hj, line_other hj]
    · rw [line_same, line_same]
      exact mul_le_mul_of_nonneg_left hab hi.le
  have h0 : 0 ≤ τ 0 := div_nonneg ((hT.mapsTo
    (line_mem hd hx i (left_mem_Icc.mpr zero_le_one))).1 i) hi.le
  have h1 := ratio hr (density_cont d hp x i).continuousOn
    (fun _ ht => (density_pos hd hp hx i ht).le) hτ hm h0 hD ht hC hL hH hb
  have he (t : ℝ) (ht : t ∈ U) : t ≤ r ↔ line d x i t i ≤ h := by
    rw [line_same, mul_comm, ← le_div_iff₀ hi]
    exact (le_min_iff.trans (and_iff_right ht.2))
  have h2 : look d p x i (fun w => small h (w i) (T w i)) =
      ∫ t in U, small r t (τ t) * density d p x i t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht' => ?_
    have h3 : 2 * τ t < t ↔ 2 * T (line d x i t) i < line d x i t i := by
      rw [line_same, show τ t = T (line d x i t) i / d i by rfl, ← mul_div_assoc,
        div_lt_iff₀ hi, mul_comm t]
    simp only [small, he t ht', h3]
  have h4 : look d p x i (fun w => shortfall h (w i) (jac T w i i)) =
      ∫ t in U, shortfall r t (D t) * density d p x i t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht' => ?_
    simp only [shortfall, he t ht', D]
  rw [h2, h4]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
