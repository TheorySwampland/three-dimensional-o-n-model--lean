module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Axis
import Mathlib.Tactic

/-! Selection of the direction of the full torus mean. The field is
small per site, but its total strength need not dominate a power of
the width. The constants are uniform over bounded aspect ratios. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open High (Torus)
open scoped InnerProductSpace

variable {N : ℕ+} {β m δ : ℝ}

private theorem alternative (hm : 0 < m) (hm' : m ≤ 1) (hδ : 0 < δ)
    {x : SpinSpace N} (h : δ ≤ ‖x - m • (Direction.north N).val‖) :
    x 0 ≤ m - δ^2/4 ∨ m^2 + δ^2/2 ≤ ‖x‖^2 := by
  have hn : ⟪x, (Direction.north N).val⟫_ℝ = x 0 := by
    simp [Direction.north, EuclideanSpace.inner_single_right]
  have hs := pow_le_pow_left₀ hδ.le h 2
  rw [norm_sub_sq_real, real_inner_smul_right, hn, norm_smul, Real.norm_of_nonneg hm.le,
    norm_eq_of_mem_sphere, mul_one] at hs
  refine or_iff_not_imp_left.mpr fun hx => ?_
  nlinarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg δ),
    mul_lt_mul_of_pos_left (lt_of_not_ge hx) hm]

private theorem field_radius (N : ℕ+) (β : ℝ) (P : ℕ) (hδ : 0 < δ) :
    ∃ h₀ > (0:ℝ), ∀ᶠ L : ℕ+ in atTop, ∀ a b d : ℕ+, Size P L a b d →
      ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
        (Ghost.law N β (High.box a b d) h).real
          {σ | spontaneousMagnetization N β ^ 2 + δ ≤ ‖torusMean σ‖^2} ≤
            Real.exp (-(h * Fintype.card (Torus a b d))) := by
  obtain ⟨c,hc,hr⟩ := radius N β P hδ
  refine ⟨c/3,by positivity,?_⟩
  filter_upwards [eventually_comap.mp hr] with L hL a b d hs h hh hh'
  let i : Rect P := ⟨L,a,b,d,hs⟩
  let H := h * (Fintype.card i.T : ℝ)
  have hb (σ : PeriodicConfig N i.T) : |h * total 0 σ| ≤ H := by
    have hu : |torusMean σ 0| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ..).trans (Typical.mean_bound σ)
    rw [Shape.total_eq,← mul_assoc,abs_mul,abs_of_nonneg
      (mul_nonneg hh (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) hu
  refine (perturb (μ := (torusLaw N β i.p).toMeasure)
    ((continuous_total (0 : Fin N) i.T).const_mul h).measurable hb
    (measurableSet_le measurable_const ((continuous_torusMean N i.T).norm.pow 2).measurable)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hL i rfl) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  change -c * (Fintype.card i.T : ℝ) + 2 * H ≤ -H
  unfold H
  linarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (Fintype.card i.T) :
    (0:ℝ) ≤ Fintype.card i.T)]

/-- At every fixed accuracy the failure probability decays exponentially
in the total field hV, also when hV is logarithmic in the width. -/
theorem vector (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (P : ℕ) (hδ : 0 < δ) :
    ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ ∀ᶠ L : ℕ+ in atTop,
      ∀ a b d : ℕ+, Size P L a b d → ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
        (Ghost.law N β (High.box a b d) h).real
          {σ | δ ≤ ‖torusMean σ - spontaneousMagnetization N β • (Direction.north N).val‖} ≤
            C * Real.exp (-c * (h * Fintype.card (Torus a b d))) := by
  obtain ⟨C,c,hC,hc,hl⟩ := longitudinal hN hβ hm P (by positivity : 0 < δ^2/4)
  obtain ⟨h₀,hh₀,hr⟩ := field_radius N β P (by positivity : 0 < δ^2/2)
  refine ⟨C+1,min c 1,h₀,by positivity,lt_min hc one_pos,hh₀,?_⟩
  filter_upwards [hl,hr] with L hL hR a b d hs h hh hh'
  have hsub : {σ : PeriodicConfig N (Torus a b d) |
        δ ≤ ‖torusMean σ - spontaneousMagnetization N β • (Direction.north N).val‖} ⊆
      {σ | torusMean σ 0 ≤ spontaneousMagnetization N β - δ^2/4} ∪
      {σ | spontaneousMagnetization N β ^ 2 + δ^2/2 ≤ ‖torusMean σ‖^2} :=
    fun _ hσ => alternative hm (spontaneousMagnetization_mem_Icc N β).2 hδ hσ
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add (hL a b d hs h hh) (hR a b d hs h hh hh')).trans ?_
  have hH : 0 ≤ h * (Fintype.card (Torus a b d) : ℝ) := by positivity
  rw [add_mul,one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c 1)) hH)) hC.le) ?_
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  exact mul_le_of_le_one_left hH (min_le_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
