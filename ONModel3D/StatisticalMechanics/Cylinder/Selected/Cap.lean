module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Moment
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Pole
public import ONModel3D.StatisticalMechanics.BondTransform
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Radial
import Mathlib.Tactic

/-! A north-pole cap yields a positive lower bound for the radial field factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

theorem cap (N : ℕ+) {z : ℝ} (hz : z < 1) :
    ∃ U : ℝ, 0 < U ∧ ∀ t : ℝ, 0 ≤ t → U * Real.exp (t*z) ≤ Shape.Phi N t := by
  let A : Set (Spin N) := {x | z < x.val 0}
  have hA : IsOpen A := isOpen_lt continuous_const (spinCoordinate N 0).continuous
  have hA' : A.Nonempty := ⟨Direction.north N, by
    change z < (Direction.north N).val 0
    simpa only [Direction.north_apply, ite_true] using hz⟩
  refine ⟨(sphereLaw N).real A, ENNReal.toReal_pos
    (hA.measure_pos (sphereLaw N) hA').ne' (measure_ne_top _ _), fun t ht => ?_⟩
  have hi : Integrable (fun x : Spin N => Real.exp (t * x.val 0)) (sphereLaw N) :=
    ((spinCoordinate N 0).continuous.const_mul t).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsub : A ⊆ {x : Spin N | Real.exp (t*z) ≤ Real.exp (t * x.val 0)} :=
    fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) ht)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) hi _)

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {q z U : ℝ}

theorem factor (hh : 0 ≤ h) (hq : 0 ≤ q) (hz : 0 ≤ z) (hU : 0 < U)
    (hc : ∀ t : ℝ, 0 ≤ t → U * Real.exp (t*z) ≤ Shape.Phi N t) :
    (Typical.moment N β p 0 - q^2) * (U * Real.exp (h * Fintype.card T * (q*z))) ≤
      Activation.fieldFactor β p (0 : Fin N) h := by
  let V := (Fintype.card T : ℝ)
  let μ := (torusLaw N β p).toMeasure
  have hi : Integrable (fun σ => ‖torusMean σ‖ ^ 2) μ :=
    ((continuous_torusMean N T).norm.pow 2).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hj := ((Shape.continuous_Phi N).comp ((continuous_torusMean N T).norm.const_mul
    (h * V))).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have he : (Typical.law N β p 0).toMeasure = μ := by
    have hs : (Typical.source (N := N) (T := T) 0) = 0 :=
      funext fun _ => zero_mul _
    rw [Typical.law, ProbabilityMeasure.coe_mk, hs]
    exact tilted_zero μ
  rw [Shape.factor_radial, Typical.moment, he, ← show (∫ _ : PeriodicConfig N T, q^2 ∂μ) = q^2 by
    rw [integral_const, probReal_univ, one_smul], ← integral_sub hi (integrable_const _),
    ← integral_mul_const]
  apply integral_mono ((hi.sub (integrable_const _)).mul_const _) hj
  intro σ
  dsimp only [Pi.sub_apply, Function.comp_apply]
  by_cases hq' : q ≤ ‖torusMean σ‖
  · refine le_trans ?_ (hc _ (by positivity))
    exact (mul_le_of_le_one_left (by positivity) (by
      nlinarith [Typical.mean_bound σ, norm_nonneg (torusMean σ), sq_nonneg q])).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by positivity)) hz))
          hU.le)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hq') 2)) (by positivity)).trans
      (Shape.Phi_pos _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
