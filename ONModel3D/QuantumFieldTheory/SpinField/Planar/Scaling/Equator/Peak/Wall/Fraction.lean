module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # A fixed proportion of the outer free wall

The support at one time controls the free prediction at an earlier,
unrounded time. Only one fixed logarithmic offset is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error spacing)
open Set MeasureTheory Real
open Selection.Observation.Estimate.Discrete (vector)
open Selection.Observation.Estimate.Single (prediction_compare)
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O L : Set Z} {m : Z → ℝ}


/-- Decay in shifted times gives decay of each prediction at every
fixed physical fraction. Integer rounding is applied only to the wall. -/
theorem Table.fixed_fraction (h : Table V T α κ ξ t₀ K) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hv : ∀ u : ℝ, Tendsto (fun i => signal V (t i + u)) atTop (𝓝 0))
    (ρ : ℝ) (hρ : 0 < ρ) (j : Fin 3)
    (hloc : ∀ r > (0:ℝ), ∀ᶠ s in atTop,
      DependsOn (vector (spacing s) (V s) j) (box (initial r s) : Set Site)) :
    Tendsto (fun i => prediction (vector (spacing (t i)) (V (t i)) j) (initial ρ (t i)))
      atTop (𝓝 0) := by
  let u := log (ρ/2)
  have he : exp u = ρ/2 := exp_log (by positivity)
  have hu : Tendsto (fun i => t i + u) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [ht.eventually_ge_atTop (a-u)] with i hi
    exact sub_le_iff_le_add.mp hi
  obtain ⟨H,hH,hpin⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  have hb := physical_window h.alpha h.kappa (half_pos h.power) (half_lt_self h.power)
    h.unit h.room h.compare h.bounded |u|
  have hlim : Tendsto (fun i => error (ξ/2) (t i)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos h.power)).comp ht)
  have hc := ((hv u).add hlim).const_mul (H * exp (-u)^4)
  rw [add_zero,mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => prediction_nonneg ..) ?_
  filter_upwards [ht.eventually hb,ht.eventually_ge_atTop t₀,
    ht.eventually (hloc _ (exp_pos u)), (tendsto_terminal.comp ht).eventually_ge_atTop 1,
    (tendsto_terminal.comp hu).eventually_ge_atTop 1] with i hi hbo hl hn hn'
  have h₁ : terminal (t i + u) ≤ initial ρ (t i) := by
    refine Nat.floor_mono ?_
    rw [exp_add,he]
    have hn₁ : 1 ≤ (terminal (t i):ℝ) := by exact_mod_cast hn
    linarith only [mul_lt_mul_of_pos_left
      (show exp (t i) < terminal (t i) + (1:ℝ) from Nat.lt_floor_add_one _) hρ,
      mul_le_mul_of_nonneg_left hn₁ hρ.le]
  have h₂ : initial (exp u) (t i) ≤ terminal (t i + u) := by
    apply Nat.floor_mono
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le) (exp_pos _).le
  have hx := hl.mono (Finset.coe_subset.mpr (Cut.box_subset h₂))
  have hv' := prediction_compare hH hpin hn' h₁
    (Discrete.bounded_vector (h.bounded _ hbo) _ j) hx
  have hp := hi (t i+u) (by rw [add_sub_cancel_left]) j
  rw [sub_add_eq_sub_sub,sub_self,zero_sub] at hp
  exact hv'.trans ((mul_le_mul_of_nonneg_left hp hH.le).trans_eq (mul_assoc ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
