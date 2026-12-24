module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Paint
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Boundary
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Domination
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Periodic laws in a homogeneous field along an arbitrary axis. Gaussian
domination holds with the constant of the zero-field model, and a Gibbs state
of the field costs at most a surface factor against a periodic law on every
cube, continuity/scalar-variance/field.md and signal.md. -/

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
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {k : ℕ}

open FixedCenter.Large.Response (siteWeight continuous_siteWeight weightedPartition
  weightedPartition_le)

/-- The field factor of one spin. -/
def spinWeight (e : Spin N) (H : ℝ) : C(Spin N, ℝ) :=
  ⟨fun s => Real.exp (H * ⟪e.val, s.val⟫_ℝ),
    (continuous_const.mul (continuous_const.inner continuous_subtypeVal)).rexp⟩

theorem siteWeight_pos (e : Spin N) (H : ℝ) {I : Type} [Fintype I] (η : I → Spin N) :
    0 < siteWeight (spinWeight e H) η := Finset.prod_pos fun _ _ => Real.exp_pos _

/-- The weight of a periodic configuration in the field. -/
def periodWeight (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) (η : PeriodicConfig N T) : ℝ :=
  torusWeight β p η * siteWeight (spinWeight e H) η

theorem continuous_periodWeight (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) :
    Continuous (periodWeight β p e H) :=
  (continuous_torusWeight N β p).mul (continuous_siteWeight _ T)

theorem periodWeight_pos (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) (η : PeriodicConfig N T) :
    0 < periodWeight β p e H η := mul_pos (Real.exp_pos _) (siteWeight_pos e H η)

omit [AddCommGroup T] in
theorem integrable_period {F : PeriodicConfig N T → ℝ} (hF : Continuous F) :
    Integrable F (spinProduct N T) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The periodic expectation in the field. -/
def periodMean (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) (F : PeriodicConfig N T → ℝ) : ℝ :=
  (∫ η, F η * periodWeight β p e H η ∂spinProduct N T) /
    ∫ η, periodWeight β p e H η ∂spinProduct N T

theorem integral_periodWeight_pos (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) :
    0 < ∫ η, periodWeight β p e H η ∂spinProduct N T := by
  have hc : Continuous fun η => Real.log (periodWeight β p e H η) :=
    (continuous_periodWeight β p e H).log fun η => (periodWeight_pos β p e H η).ne'
  have h := integral_exp_pos (μ := spinProduct N T) (integrable_period hc.rexp)
  simpa only [Real.exp_log (periodWeight_pos β p e H _)] using h

/-- Gaussian domination for the periodic law in the field. -/
theorem periodMean_pairing_le (hβ : 0 < β) (e : Spin N) (H : ℝ) (f : Periodic.Fields N k) (t : ℝ) :
    periodMean β (dyadicProjection k) e H (fun η => Real.exp (t * Periodic.pairing f η)) ≤
      Real.exp (t^2 * (Periodic.energy f / β) / 2) := by
  let w := spinWeight e H
  have hz : 0 < Periodic.zeroFactor k β := Real.exp_pos _
  have hs (F : Periodic.Config N k → ℝ) :
      (∫ η, F η * periodWeight β (dyadicProjection k) e H η ∂spinProduct N (DyadicTorus k)) *
        Periodic.zeroFactor k β = ∫ η, F η * (Periodic.shiftedWeight β 0 η * siteWeight w η)
          ∂spinProduct N (DyadicTorus k) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [periodWeight, Periodic.shiftedWeight_zero, w]
    ring
  have h1 := hs fun _ => 1
  simp only [one_mul] at h1
  rw [periodMean, div_le_iff₀ (integral_periodWeight_pos _ _ _ _), ← mul_le_mul_iff_left₀ hz,
    mul_assoc, h1, hs]
  have he : (∫ η, Real.exp (t * Periodic.pairing f η) *
      (Periodic.shiftedWeight β 0 η * siteWeight w η) ∂spinProduct N (DyadicTorus k)) =
      weightedPartition w β ((-t / β) • f) * Real.exp (t^2 * (Periodic.energy f / β) / 2) := by
    rw [weightedPartition, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have := Periodic.shiftedWeight_line hβ f t η
    simp only [← mul_assoc, this]
    ring
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left (weightedPartition_le w hβ.le _) (Real.exp_pos _).le

/-- Any two unit exteriors of a cube are comparable at a surface cost. -/
theorem expectation_le_exterior (β : ℝ) (e : Spin N) (H : ℝ) (r : ℕ)
    (σ τ : SpinConfiguration N) {F : Pattern N (box (r+1)) → ℝ} (hF : Continuous F)
    (hp : ∀ η, 0 ≤ F η) : fieldExpectation β e H (box (r+1)) (fun x => (σ x).val) F ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        fieldExpectation β e H (box (r+1)) (fun x => (τ x).val) F := by
  let Λ := box (r+1)
  let K := Real.exp (124 * |β| * ((box (r+1) \ box r).card : ℝ))
  let q (σ : SpinConfiguration N) (η : Pattern N Λ) :=
    Real.exp (Upper.fieldEnergy e H Λ η) * weight β Λ (fun x => (σ x).val) η
  have hK : 0 < K := Real.exp_pos _
  have hq (σ) : Continuous (q σ) :=
    (Upper.continuous_fieldEnergy e H Λ).rexp.mul (continuous_weight β Λ _)
  have hi {G : Pattern N Λ → ℝ} (hG : Continuous G) : Integrable G (reference N Λ) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hq0 (σ) (η) : 0 < q σ η := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hz (σ) : 0 < ∫ η, q σ η ∂reference N Λ := by
    have hh := integral_exp_pos (μ := reference N Λ) (f := fun η => Real.log (q σ η))
      (by simpa only [Real.exp_log (hq0 σ _)] using hi (hq σ))
    simpa only [Real.exp_log (hq0 σ _)] using hh
  have hn (σ : SpinConfiguration N) (x : Site) : ‖(σ x).val‖ ≤ 1 := (norm_eq_of_mem_sphere _).le
  have hle (σ τ) (η) : q σ η ≤ K * q τ η :=
    (mul_le_mul_of_nonneg_left (Upper.weight_le β r (hn σ) (hn τ) η) (Real.exp_pos _).le).trans_eq
      (mul_left_comm _ _ _)
  have h₁ : (∫ η, F η * q σ η ∂reference N Λ) ≤ K * ∫ η, F η * q τ η ∂reference N Λ := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hF.mul (hq σ))) ((hi (hF.mul (hq τ))).const_mul K) fun η =>
      (mul_le_mul_of_nonneg_left (hle σ τ η) (hp η)).trans_eq (mul_left_comm _ _ _)
  have h₂ : (∫ η, q τ η ∂reference N Λ) ≤ K * ∫ η, q σ η ∂reference N Λ := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hq τ)) ((hi (hq σ)).const_mul K) (hle τ σ)
  have h₃ : 0 ≤ ∫ η, F η * q τ η ∂reference N Λ :=
    integral_nonneg fun η => mul_nonneg (hp η) (hq0 τ η).le
  have hKK : Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) = K * K := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [Upper.fieldExpectation_quotient, Upper.fieldExpectation_quotient, hKK]
  change (∫ η, F η * q σ η ∂reference N Λ) / (∫ η, q σ η ∂reference N Λ) ≤
    K * K * ((∫ η, F η * q τ η ∂reference N Λ) / ∫ η, q τ η ∂reference N Λ)
  rw [← mul_div_assoc, div_le_div_iff₀ (hz σ) (hz τ)]
  refine (mul_le_mul h₁ h₂ (hz τ).le (mul_nonneg hK.le h₃)).trans_eq ?_
  ring

omit [AddCommGroup T] in
theorem integral_nonneg_of_overwrite {I : Type} [Fintype I] (j : I ↪ T)
    {F : (T → Spin N) → ℝ} (hi : Integrable F (spinProduct N T))
    (hz : ∀ σ, 0 ≤ ∫ η, F (overwrite j σ η) ∂spinProduct N I) :
    0 ≤ ∫ σ, F σ ∂spinProduct N T := by
  let J := {t : T // t ∉ Set.range j}
  let d : I ⊕ J ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have he (η : I → Spin N) (ζ : J → Spin N) :
      joinSpins N d (η,ζ) = overwrite j (joinSpins N d (fun _ => s,ζ)) η := by
    funext t
    obtain ⟨i | k, rfl⟩ := d.surjective t
    · rw [joinSpins_left, show d (.inl i) = j i from rfl, overwrite_at]
    · have hn : d (.inr k) ∉ Set.range j := k.property
      rw [overwrite_outside j _ _ hn, joinSpins_right, joinSpins_right]
  rw [integral_joinSpins d hi]
  refine integral_nonneg fun ζ => ?_
  refine (hz (joinSpins N d (fun _ => s,ζ))).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun η => (congrArg F (he η ζ)).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
