module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Test

/-! The marked upper bounds available before the low estimates are closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open Joint.Control (sheet width width_pos)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w p δ b u : ℝ}
  {Λ : Scale ↥(slab s w R)} {B : One.Column S ↥(slab s w R)} {ξ : Record K}

variable {τ C D E z σ : ℝ} {ℓ : ℕ} {v : ℝ} {hp : 0 < p} {hu : 0 < u}

/-- The provisional moment inequalities and the path tests before the stop. -/
structure Bound (B : One.Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b u : ℝ) : Prop where
  constant : B.F = fun _ => 1
  moment : 0 < p
  positive : 0 < u
  checked : Checked B m J Λ δ u
  provisional : (tests B m J Λ moment δ positive).Bounded S.chance.tree b

namespace Bound

variable (h : Bound B m J Λ p δ b u)
include h

theorem peak (U : Mark R) :
    S.chance.tree.moment p (B.peak (weight B.site m J Λ U)) ≤ u*b*U.size^δ := by
  have h₀ := h.provisional U
  rw [scale] at h₀
  change S.chance.tree.moment p _ ≤ b ^ (1:ℕ) * _ at h₀
  rw [pow_one,mul_left_comm,← mul_assoc] at h₀
  exact (Joint.moment_le h.moment.le (B.peak_nonneg _)
    (fun _ => le_add_of_nonneg_right (show 0 ≤ B.pulse _ _ from Real.sqrt_nonneg _))).trans h₀

theorem pulse (U : Mark R) :
    S.chance.tree.moment p (B.pulse (weight B.site m J Λ U)) ≤ u*b*U.size^δ := by
  have h₀ := h.provisional U
  rw [scale] at h₀
  change S.chance.tree.moment p _ ≤ b ^ (1:ℕ) * _ at h₀
  rw [pow_one,mul_left_comm,← mul_assoc] at h₀
  exact (Joint.moment_le h.moment.le (fun _ => Real.sqrt_nonneg _)
    (fun ξ => le_add_of_nonneg_left (B.peak_nonneg _ ξ))).trans h₀

theorem paths (U : Mark R) :
    ∃ a : Record K → ℝ, Joint.One S.chance.tree p δ b u U a ∧
      ∀ ξ, ∀ k < S.time ξ, ‖B.path (weight B.site m J Λ U) k ξ‖ ≤ a ξ := by
  let c := weight B.site m J Λ U
  let a (ξ : Record K) := min (B.peak c ξ) (u * width δ U)
  have h₀ (ξ) : 0 ≤ a ξ := le_min (B.peak_nonneg c ξ)
    (mul_nonneg h.positive.le (width_pos _ _).le)
  exact ⟨a,⟨h₀,fun _ => min_le_right _ _,
    (Joint.moment_le h.moment.le h₀ (fun _ => min_le_left _ _)).trans (h.peak U)⟩,fun ξ _ hk =>
      le_min (B.le_peak c ξ (hk.le.trans (S.le ξ))) (h.checked.path h.constant U hk)⟩

theorem exposed (ha : Ahead B.site m Λ) (hL : 3 < Λ.L) (hJ : 4 ≤ J)
    (hm : ∀ x, count B.site x K ≤ m) (hJ' : J ≤ 2*m) (hτ : 0 ≤ τ)
    (hg : ∀ k ξ, B.γ k ξ ^2 ≤ τ/m) (U : Mark R) :
    Joint.One S.chance.tree p δ b (20 * √τ * Λ.v^4 * u) U (fun ξ =>
      Schatten.norm 2 (Lift.sheet B.site m (U.label s w) (thermal S B.Q B.site B.γ ξ))) := by
  obtain ⟨a,ha',hz⟩ := h.paths U
  refine (ha'.scale h.moment (by positivity : 0 ≤ 20 * √τ * Λ.v^4)).le h.moment.le
    (fun _ => Schatten.norm_nonneg _ _) fun ξ => ?_
  exact exposure h.constant ha hL hJ hm hJ' hτ (fun k => hg k ξ) _ (ha'.nonneg ξ) (hz ξ)

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
