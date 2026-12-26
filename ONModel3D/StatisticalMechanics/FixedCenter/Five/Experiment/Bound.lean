module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Result
import Mathlib.Tactic

/-! The forward and reverse changes of variables are used at time s with
reverse step s(1-s). Both experiments pay the same angular entropy and
price terms. Only the displacement estimate depends on the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment

open MeasureTheory Set Passage
open Heat (truncated regular_truncated)
open Transport (point energy)
open Coordinate (Gradient encode)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ y : E → ℝ} {d : V → ℝ} {D t b h Y CL L K M s σ : ℝ} {R : ℕ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {g : (V → ℝ) → V → ℝ}
local notation "X" => (V → ℝ)

open Linear (replica displacement Dissipative)

theorem field_constant : 0 ≤ 8 * Coordinate.bound :=
  mul_nonneg (by norm_num) Coordinate.bound_pos.le

theorem dissipative_constant : (1 : ℝ) ≤ 3 + 8 * Coordinate.bound := by
  linarith only [field_constant]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A : Matrix (Option κ) (Option κ) ℝ} {heat : ℝ}

omit [DecidableEq κ] in
theorem size_le (a : Setting u v J s₀ d D t b h Y π y CL L K M s R)
    (hκ : Fintype.card (Option κ) ≤ 2 * R + 1) :
    Real.sqrt (Fintype.card (Option κ) : ℝ) * (2 * h) ≤ b := by
  refine le_trans ?_ a.amp
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (mul_nonneg (by norm_num) a.cut.le)
  exact_mod_cast hκ

theorem mixed (a : Setting u v J s₀ d D t b h Y π y CL L K M s R)
    (hg : Gradient π (truncated h) s (2 * h) g) (hCL : 0 ≤ CL)
    (γ : κ → Bool) (hσ : 0 < σ) (he : 0 ≤ heat)
    (hκ : Fintype.card (Option κ) ≤ 2 * R + 1)
    (hA : Dissipative A (3 + 8 * Coordinate.bound))
    (hX' : (∫ ω, Tangent.square (displacement A s (Coordinate.field b d g)
      (encode b (fun p => d p.2) ω.1)) ∂Replica.law (π.map (point s)) γ σ) ≤
        Tangent.charge * R * σ ^ 2 * (Y + heat)) :
    (∫ ω, ∑ i, slope a g (replica ω.1 none) i *
      displacement A s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1) (none, i)
        ∂Replica.law (π.map (point s)) γ σ) ≤
      Change.factor D Tangent.charge CL * (M + R * (1 + K) ^ 2 *
        (Y + energy (truncated h) π s + heat)) := by
  have := a.toReady.prob
  have hs := interior_time a
  have hb := width_pos a
  have hH := (regular_truncated a.cut).nonneg_bound
  have hd := a.box.pos
  have hA' := Tangent.field_bound a.toReady hs hg
  have hLip := hg.field_lipschitz hb hd hH
  have hℓ := mul_pos hs.1 (sub_pos.mpr hs.2)
  obtain ⟨ha, hw, hi, hy⟩ := a.entropy s hs
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast a.posR
  have hr : Fintype.card (Option κ) ≤ 3 * R := by
    have hr := a.posR
    omega
  have hmR : (Fintype.card (Option κ) : ℝ) ≤ 3 * R := by exact_mod_cast hr
  have hn : Fintype.card (Option κ) ≤ 3 * Fintype.card (Fin R) := by
    rwa [Fintype.card_fin]
  have hX := Tangent.move_le a.toReady hs hg γ hσ hA dissipative_constant hn
  have hZ := Tangent.jac_le a.toReady hs hg γ hσ hn
  rw [Fintype.card_fin] at hX hZ
  have hu := Change.bound (γ := γ) (t := y) a.net hb a.box hA hA' le_rfl hs hℓ le_rfl hLip
    hσ (zero_le_one.trans a.level) a.penalty hb.le (hg.field_bounded hb hd) (size_le a hκ)
    ha hw hi hy (measurable_sites a hg) (count_le a hg) a.first (price_bound a) le_rfl le_rfl
  exact hu.trans (Change.compress a.toReady Tangent.charge_nonneg hCL a.gain
    (Transport.energy_nonneg (truncated h) π s) he a.level a.exp_le a.penalty a.limit
    hR (Nat.cast_nonneg _) hmR hσ (time_product a).1 (time_product a).2
    le_rfl le_rfl le_rfl hX hX' hZ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment
end
