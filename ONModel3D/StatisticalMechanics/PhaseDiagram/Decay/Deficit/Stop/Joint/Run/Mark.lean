module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Full

/-! Absorbing the positive-order starting gain and the single exceptional report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {b : ℝ}
local notation "γ" => One.rate P (unit i j ν R)
local notation "v" => P.keepDrift (signal i j _) (g K)
local notation "B₀" => H.scalar S

include H in
theorem enlarged : E.board.Λ.v ≤ r.y := by
  change r.y/4 ≤ r.y
  linarith [H.fit.positive]

theorem warm_le (U : Mark R) (ξ : Record K) :
    ‖(B₀).path (Four.weight P.site m J H.Λ U) 0 ξ‖ ≤ 10*r.k*U.size^δ := by
  have h₀ := ((B₀).start_le E.board.Λ (m := m) (J := J) H.fit.positive
    H.enlarged ((Four.promote U).label s w) ξ).trans (H.warm ξ (Four.promote U))
  rw [Four.promote_label,Four.promote_zero,zero_add,Four.promote_size] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_right H.initial (Real.rpow_nonneg U.size_pos.le _))

include H in
theorem step_room (U : Mark R) :
    r.x^2 * U.size^(2*δ) ≤ (r.u * Joint.Control.width δ U)^2 := by
  have h₁ : r.x ≤ r.u := by linarith [H.fit.room,H.fit.extra_le,H.fit.margin]
  have h₂ : U.size^δ ≤ Joint.Control.width δ U :=
    Real.rpow_le_rpow_of_exponent_ge U.size_pos U.size_le (by linarith [H.layout.positive] : δ/2 ≤ δ)
  have hi := U.size_pos
  rw [mul_pow,mul_comm 2 δ,Real.rpow_mul hi.le,Real.rpow_two]
  exact mul_le_mul (pow_le_pow_left₀ H.fit.extra.le h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
    (sq_nonneg _) (sq_nonneg _)

include H in
theorem small_mark : δ ≤ 1/1000 := by linarith [H.layout.small]

include H in
theorem tiny_plain : r.x^2 ≤ (r.plain τ)^2 := by
  have h₁ : r.x ≤ r.plain τ := by
    linarith [H.fit.residual_le τ,H.fit.cubic_pos τ,H.fit.extra]
  exact pow_le_pow_left₀ H.fit.extra.le h₁ 2

include H in
theorem warm_small : H.opening ≤ 1 := by
  linarith [H.initial,H.fit.slack,H.fit.small,H.fit.margin]

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
