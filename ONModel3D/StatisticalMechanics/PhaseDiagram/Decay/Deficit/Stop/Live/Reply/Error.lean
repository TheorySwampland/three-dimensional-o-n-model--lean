module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Reply.Three
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Mask

/-! The two moving errors consist of a within-phase change, a live
drift, and the error at the initial kept density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {z c : ℝ}

/-- Initial and within-phase errors at a common scale. -/
structure Small (D : Plan T site m τ) (S : Low.Stop T) (δ σ : ℝ) : Prop where
  pair : ∀ ξ (I : Mark R), norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x)
    (Matrix.of ((S.path D.tame ξ).two 0) - Matrix.of D.Z₂)) ≤ 4 * σ * I.size^δ
  triple : ∀ ξ (I : Mark R), norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x.1)
    (Low.initThree (S.path D.tame ξ) - Matrix.of fun z x => D.Z₃ z x.1 x.2)) ≤ 4 * σ * I.size^δ
  two : ∀ ξ (I : Mark R),
    √(4*τ / m * ((Fintype.card ↥(slab s w R) : ℝ)^2 * Low.moveTwo (S.path D.tame ξ))) ≤
      σ * I.size^δ
  three : ∀ ξ (I : Mark R),
    √(4*τ / m * ((Fintype.card ↥(slab s w R) : ℝ)^2 * Low.moveThree (S.path D.tame ξ))) ≤
      σ * I.size^δ

theorem filter_le {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (M : Matrix X Y ℝ)
    (P : Y → Prop) (Q : X → Prop) :
    norm 2 (Low.keep (fun k x => P x ∧ Q k) M) ≤ norm 2 (Low.keep (fun _ x => P x) M) := by
  refine Low.norm_two_le fun k x => ?_
  by_cases h : Q k <;> simp [Low.keep,h]

theorem price_error {r u d f g : ℝ} (hq : 0 ≤ r) (hq' : r ≤ 2) (hg : 0 ≤ g) (he : d ≤ g)
    (hi : f ≤ 4*g) {v : ℝ} (hv : v ≤ u) : d + 2*v + 2*(r*f) ≤ 17*g + 2*u := by
  have h₁ := mul_le_mul_of_nonneg_left hi hq
  have h₂ := mul_le_mul_of_nonneg_right hq' hg
  linarith

namespace Small

variable (h : D.Small S δ σ)
include h

theorem one (hσ : 0 ≤ σ) (I : Mark R) (ξ : Record K) :
    (D.family S).err₁ (Lift.test (I.label s w)) ξ ≤
      17*σ*I.size^δ + 2 * norm 2 (Low.keep (fun _ x => Lift.test (I.label s w) x)
        (Matrix.of (Low.maskOne site m (S.first D.Q D.v ξ)))) := by
  have hτ : 0 ≤ 4*τ := by linarith [D.nonneg]
  have h₂ : √(4*τ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [D.small]⟩
  refine (Low.errOne_mask_shift (δ₁ := S.first D.Q D.v ξ) (S.path D.tame ξ)
    D.Z₂ D.Z₃ D.step D.many (D.g_sq S ξ) hτ (Fintype.card ↥(slab s w R))
    (Lift.test (I.label s w)) site).trans ?_
  have h₁ := h.pair ξ I
  rw [mul_assoc] at h₁
  rw [mul_assoc 17]
  exact price_error (Real.sqrt_nonneg _) h₂ (mul_nonneg hσ (Real.rpow_nonneg I.size_pos.le _))
    (h.two ξ I) h₁ (filter_le _ _ _)

theorem two_le (hσ : 0 ≤ σ) (I : Mark R) (ξ : Record K) :
    (D.family S).err₂ (Lift.test (I.label s w)) ξ ≤
      17*σ*I.size^δ + 2 * norm 2 (Low.keep
        (fun _ (x : ↥(slab s w R) × ↥(slab s w R)) => Lift.test (I.label s w) x.1)
        (Matrix.of fun k x => Low.maskTwo site m (S.second D.Q D.v ξ) k x.1 x.2)) := by
  have hτ : 0 ≤ 4*τ := by linarith [D.nonneg]
  have h₂ : √(4*τ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [D.small]⟩
  refine (Low.errTwo_mask_shift (δ₂ := S.second D.Q D.v ξ) (S.path D.tame ξ)
    D.Z₂ D.Z₃ D.step D.many (D.g_sq S ξ) hτ (Fintype.card ↥(slab s w R))
    (Lift.test (I.label s w)) site).trans ?_
  have h₁ := h.triple ξ I
  rw [mul_assoc] at h₁
  rw [mul_assoc 17]
  exact price_error (Real.sqrt_nonneg _) h₂ (mul_nonneg hσ (Real.rpow_nonneg I.size_pos.le _))
    (h.three ξ I) h₁ (filter_le _ _ _)

end Small

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
