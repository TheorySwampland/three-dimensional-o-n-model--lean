module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.FlowLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Pair
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two independent spins and their overlap, continuity/scalar-variance/signal.md,
lines 82–90, and finite.md, lines 45–70. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem raw_signal {C m : ℝ} {U : Finset Site}
    (hs : ∀ b : Site → ℝ,
      (∫ σ, Real.exp (∑ x ∈ U, b x * ((σ x).val 0 - m)) ∂ν.toMeasure) ≤
        Real.exp (C * (∑ x ∈ U, ∑ y ∈ U, |b x*b y| / (1+dist x y))))
    (b : Site → ℝ) (a : ℝ) (hb : ∀ x, |b x| = |a|) :
    (∫ σ, Real.exp (∑ x ∈ U, b x * (σ x).val 0) ∂ν.toMeasure) ≤
      Real.exp ((∑ x ∈ U, b x*m) + C * (a^2 * ∑ x ∈ U, ∑ y ∈ U, (1+dist x y)⁻¹)) := by
  have he (σ : SpinConfiguration 1) :
      (∑ x ∈ U, b x * (σ x).val 0) = (∑ x ∈ U, b x*m) + ∑ x ∈ U, b x * ((σ x).val 0 - m) := by
    simp only [mul_sub, Finset.sum_sub_distrib, add_sub_cancel]
  have hw : (∑ x ∈ U, ∑ y ∈ U, |b x*b y| / (1+dist x y)) =
      a^2 * ∑ x ∈ U, ∑ y ∈ U, (1+dist x y)⁻¹ := by
    simp only [abs_mul, hb, ← sq, sq_abs, div_eq_mul_inv, Finset.mul_sum]
  simp_rw [he, Real.exp_add]
  rw [integral_const_mul, ← hw]
  exact mul_le_mul_of_nonneg_left (hs b) (Real.exp_pos _).le

theorem overlap {β : ℝ} (hb : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : magnetization ν 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Finset Site, U.Nonempty →
      (ν.toMeasure.prod ν.toMeasure).real
        {p | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0} ≤
      Real.exp (-c * (U.card:ℝ)^2 / (∑ v ∈ U, ∑ w ∈ U, (1+dist v w)⁻¹)) := by
  obtain ⟨C,hC,hs⟩ := signal_bound exists_flow_bound hb he
  let m := magnetization ν 0
  have hm' : m ≠ 0 := hm
  let A := C * (1+m^2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨m^4 / (4*A), by positivity, fun U hu => ?_⟩
  let D := ∑ x ∈ U, ∑ y ∈ U, (1+dist x y)⁻¹
  have hD : 0 < D := Finset.sum_pos (fun _ _ =>
    Finset.sum_pos (fun _ _ => by positivity) hu) hu
  let t := m^2 * U.card / (2*A*D)
  have ht : 0 ≤ t := by unfold t; positivity
  let F (p : SpinConfiguration 1 × SpinConfiguration 1) :=
    Real.exp (-t * ∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0)
  have hi : Integrable F (ν.toMeasure.prod ν.toMeasure) := by
    have hc : Continuous F := (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      ((Ising.siteProbe x).continuous.comp continuous_fst).mul
        ((Ising.siteProbe x).continuous.comp continuous_snd))).rexp
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun p => (show 0 ≤ F p from (Real.exp_pos _).le)) hi 1
  rw [one_mul] at hmark
  refine (measureReal_mono ?_).trans (hmark.trans ?_)
  · intro p hp
    exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) hp)
  let d := -t*m
  let g (σ : SpinConfiguration 1) := Real.exp (∑ x ∈ U, d * (σ x).val 0)
  have hg : Integrable g ν.toMeasure :=
    (continuous_finsetSum U fun x _ => continuous_const.mul (Ising.siteProbe x).continuous).rexp
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ (σ : SpinConfiguration 1) :
      (∫ τ, F (σ,τ) ∂ν.toMeasure) ≤ g σ * Real.exp (C * (t^2 * D)) := by
    have h := raw_signal (hs U) (fun x => -t * (σ x).val 0) t
      (fun x => by rw [abs_mul, Ising.abs_coordinate, mul_one, abs_neg])
    rw [Real.exp_add] at h
    have he' (x : Site) : -t * (σ x).val 0 * magnetization ν 0 = d * (σ x).val 0 :=
      mul_right_comm _ _ _
    simp_rw [he'] at h
    simpa only [F, g, D, Finset.mul_sum, mul_assoc] using h
  rw [integral_prod F hi]
  refine (integral_mono hi.integral_prod_left (hg.mul_const _) h₁).trans ?_
  rw [integral_mul_const]
  have h₂ := raw_signal (hs U) (fun _ => d) d (fun _ => rfl)
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, Finset.sum_const, nsmul_eq_mul]
  apply congrArg Real.exp
  change (U.card:ℝ) * (d*m) + C * (d^2 * D) + C * (t^2 * D) =
    -(m^4/(4*A)) * U.card^2 / D
  calc
    _ = -t * m^2 * U.card + A * t^2 * D := by unfold d A; ring
    _ = _ := by unfold t; field_simp; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
