module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Environment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Magnetization
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vector spin configuration as its orthogonal projection and a table of
signs along a unit axis. Resampling the signs of a finite region in a
homogeneous field is the Ising law at the frozen amplitudes, and it leaves
every Gibbs state of the field unchanged,
continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

/-- The absolute heights along an axis. -/
def amplitude (u : Spin N) (σ : SpinConfiguration N) : Site → ℝ := fun x => |height u (σ x)|

/-- The signs of the heights along an axis. -/
def signs (u : Spin N) (σ : SpinConfiguration N) : Site → Bool :=
  fun x => decide (0 ≤ height u (σ x))

/-- Replace the signs along an axis and keep the orthogonal projection. -/
def paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) : SpinConfiguration N :=
  fun x => Sign.flip u (ω x) (upper u (σ x))

theorem amplitude_mem (u : Spin N) (σ : SpinConfiguration N) (x : Site) :
    amplitude u σ x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, (abs_real_inner_le_norm _ _).trans_eq ?_⟩
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]

theorem height_paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) (x : Site) :
    height u (paint u σ ω x) = amplitude u σ x * sign (ω x) := by
  rw [paint, height_flip, height_abs, mul_comm]
  rfl

theorem foot_paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) (x : Site) :
    foot u (paint u σ ω x) = foot u (σ x) := foot_signs u (σ x) (ω x)

theorem projection_paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) :
    projection u (paint u σ ω) = projection u σ := funext (foot_paint u σ ω)

theorem amplitude_of_projection (h : projection u σ = projection u τ) :
    amplitude u σ = amplitude u τ :=
  funext fun x => (foot_abs u (σ x)).trans (((congrArg (fun v => Real.sqrt (1 - ‖v‖^2))
    (congrFun h x : foot u (σ x) = foot u (τ x)))).trans (foot_abs u (τ x)).symm)

theorem amplitude_paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) :
    amplitude u (paint u σ ω) = amplitude u σ :=
  amplitude_of_projection (projection_paint u σ ω)

theorem paint_of_projection (h : projection u σ = projection u τ) : paint u σ = paint u τ :=
  funext fun ω => funext fun x => congrArg (Sign.flip u (ω x)) (upper_of_foot (congrFun h x))

theorem paint_signs (u : Spin N) (σ : SpinConfiguration N) : paint u σ (signs u σ) = σ := by
  funext x
  by_cases h : 0 ≤ height u (σ x)
  · simp [paint, signs, Sign.flip, upper, h]
  · simp [paint, signs, Sign.flip, upper, h, Sign.mirror_twice]

theorem continuous_paint (u : Spin N) :
    Continuous fun p : SpinConfiguration N × (Site → Bool) => paint u p.1 p.2 := by
  refine continuous_pi fun x => ?_
  have h : Continuous fun p : Bool × Spin N => Sign.flip u p.1 p.2 := by
    refine continuous_prod_of_discrete_left.mpr fun b => ?_
    cases b
    · exact (rotateSpin (Sign.mirror u)).continuous
    · exact continuous_id
  have h1 : Continuous fun p : SpinConfiguration N × (Site → Bool) => p.2 x :=
    (continuous_apply x).comp continuous_snd
  have h2 : Continuous fun p : SpinConfiguration N × (Site → Bool) => upper u (p.1 x) :=
    (continuous_upper u).comp ((continuous_apply x).comp continuous_fst)
  exact h.comp (h1.prodMk h2)

theorem assign_eq_paint (u : Spin N) (σ : SpinConfiguration N) (b : ↥Λ → Bool) :
    assign u σ b = paint u σ (merge (signs u σ) b) := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [assign_in u σ b hx, paint, merge_in _ _ hx]
  · rw [assign_out u σ b hx, paint, merge_out _ _ hx]
    exact (congrFun (paint_signs u σ) x).symm

/-- The conditional expectation of the signs of a region, with field `H`
along `e` and the actual exterior signs. -/
def signUpdate (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  sample Λ (bond β (amplitude u σ)) (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)) (signs u σ)
    fun ω => F (paint u σ ω)

/-- The energy of a repainted configuration, up to a term without signs. -/
theorem factor_tilt (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (σ : SpinConfiguration N) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ↥Λ → Bool, factor u β σ b * tilt e H Λ (assign u σ b) =
      K * Real.exp (energy Λ (bond β (amplitude u σ))
        (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)) (merge (signs u σ) b)) := by
  refine ⟨Real.exp (β * ∑ d ∈ incidentBonds Λ,
    ⟪foot u (σ d.1), foot u (σ (target d))⟫_ℝ + H * ∑ x ∈ Λ, ⟪e.val, foot u (σ x)⟫_ℝ),
    Real.exp_pos _, fun b => ?_⟩
  rw [factor_energy, tilt_apply, ← Real.exp_add, ← Real.exp_add, Pressure.energy_apply,
    assign_eq_paint, energy]
  refine congrArg Real.exp ?_
  have h1 (d : LatticeBond) : bondValue N d (paint u σ (merge (signs u σ) b)) =
      ⟪foot u (σ d.1), foot u (σ (target d))⟫_ℝ + amplitude u σ d.1 * amplitude u σ (target d) *
        (sign (merge (signs u σ) b d.1) * sign (merge (signs u σ) b (target d))) := by
    rw [bondValue_apply, Sign.inner_split u, foot_paint, foot_paint, height_paint, height_paint]
    ring
  have h2 (x : Site) : ⟪e.val, (paint u σ (merge (signs u σ) b) x).val⟫_ℝ =
      ⟪e.val, foot u (σ x)⟫_ℝ + ⟪e.val,u.val⟫_ℝ *
        (amplitude u σ x * sign (merge (signs u σ) b x)) := by
    have hs : (paint u σ (merge (signs u σ) b) x).val = foot u (σ x) +
        (amplitude u σ x * sign (merge (signs u σ) b x)) • u.val := by
      rw [← height_paint, ← foot_paint u σ (merge (signs u σ) b) x, foot, sub_add_cancel]
    rw [hs, inner_add_right, real_inner_smul_right, mul_comm (_ * sign _)]
  simp only [h1, h2, Finset.sum_add_distrib, mul_add]
  have h3 : (∑ d ∈ incidentBonds Λ, bond β (amplitude u σ) d *
      (sign (merge (signs u σ) b d.1) * sign (merge (signs u σ) b (target d)))) =
        β * ∑ d ∈ incidentBonds Λ, amplitude u σ d.1 * amplitude u σ (target d) *
          (sign (merge (signs u σ) b d.1) * sign (merge (signs u σ) b (target d))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by unfold bond; ring
  have h4 : (∑ x ∈ Λ, site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ) x *
      sign (merge (signs u σ) b x)) = H * ∑ x ∈ Λ, ⟪e.val,u.val⟫_ℝ *
        (amplitude u σ x * sign (merge (signs u σ) b x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold site; ring
  rw [h3, h4]
  ring

theorem signUpdate_eq (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    signUpdate u β e H Λ F σ = update u β Λ (fun τ => F τ * tilt e H Λ τ) σ /
      update u β Λ (tilt e H Λ) σ := by
  obtain ⟨K, hK, h⟩ := factor_tilt (Λ := Λ) u β e H σ
  rw [signUpdate, sample_eq, update_quotient, update_quotient,
    div_div_div_cancel_right₀ (mass_pos u β Λ σ).ne']
  have h1 : (∑ b : ↥Λ → Bool, F (assign u σ b) * tilt e H Λ (assign u σ b) * factor u β σ b) =
      K * ∑ b : ↥Λ → Bool, F (paint u σ (merge (signs u σ) b)) *
        Real.exp (energy Λ (bond β (amplitude u σ)) (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ))
          (merge (signs u σ) b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, mul_comm (tilt e H Λ _), h, assign_eq_paint]
    ring
  have h2 : (∑ b : ↥Λ → Bool, tilt e H Λ (assign u σ b) * factor u β σ b) =
      K * partition Λ (bond β (amplitude u σ)) (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ))
        (signs u σ) := by
    rw [partition, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_comm, h]
  rw [h1, h2, mul_div_mul_left _ _ hK.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
