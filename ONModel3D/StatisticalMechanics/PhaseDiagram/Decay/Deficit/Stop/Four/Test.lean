module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Past
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Sheet

/-! The simultaneous scalar thresholds, one for each mark, before the common stop. -/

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

/-- The marked initial column and all positive orders of the unmarked one. -/
abbrev weight (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (U : Mark R) := One.weight site m J Λ (trim (U.label s w))

/-- The same deterministic and moment scale tests both the path and the noise. -/
def inside (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (site : Fin K → ↥(slab s w R))
    (m J : ℕ) (Λ : Scale ↥(slab s w R)) (δ u : ℝ) (k : ℕ) (ξ : Record K) :=
  k < K → ∀ U : Mark R,
    ‖before T Q (weight site m J Λ U) k ξ‖ < u * width δ U ∧
    prior T Q (weight site m J Λ U) k ξ < (u * width δ U)^2

theorem inside_known (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R)) (δ u : ℝ) (k : ℕ) :
    Known k (inside T Q site m J Λ δ u k) := by
  intro ξ η he
  simp only [inside,before_known _ _ _ _ ξ η he,prior_known _ _ _ _ ξ η he]

/-- A scalar column tested at every live time. -/
def Checked (B : One.Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (δ u : ℝ) :=
  ∀ ξ, ∀ k < S.time ξ, inside T B.Q B.site m J Λ δ u k ξ

def tests (B : One.Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (hp : 0 < p) (δ : ℝ) (hu : 0 < u) : Joint.Threshold (Mark R) K :=
  sheet hp one_ne_zero (fun U => u * width δ U) (width δ)
    (fun U => mul_pos hu (width_pos δ U)) (width_pos _)
    (fun U ξ => B.peak (weight B.site m J Λ U) ξ + B.pulse (weight B.site m J Λ U) ξ)
    (fun _ ξ => add_nonneg (B.peak_nonneg _ ξ) (Real.sqrt_nonneg _))

theorem cost (hp : 0 < p) (hu : 0 < u) {ε : ℝ} (hε : 0 ≤ ε) (hd : 4 ≤ δ*p) :
    (tests B m J Λ hp δ hu).cost ε ≤ 3 * ε^p := by
  rw [tests,Joint.Control.cost_sheet _ _ _ _ _ _ _ _ hε,mul_comm]
  exact mul_le_mul_of_nonneg_right (Joint.Control.sum_width _ hd) (by positivity)

theorem scale (hp : 0 < p) (hu : 0 < u) (U : Mark R) :
    (tests B m J Λ hp δ hu).scale U = u * U.size^δ :=
  (mul_assoc _ _ _).trans (congrArg (u * ·) (Joint.Control.width_mul δ U))

theorem reach (hp : 0 < p) (hu : 0 < u) (hF : B.F = fun _ => 1)
    (he : ¬ inside T B.Q B.site m J Λ δ u (S.time ξ) ξ) :
    ∃ U, (tests B m J Λ hp δ hu).level U ≤ (tests B m J Λ hp δ hu).X U ξ := by
  by_contra! ht
  apply he
  intro _ U
  let c := weight B.site m J Λ U
  have h : B.peak c ξ + B.pulse c ξ < u * width δ U := ht U
  rw [before_eq c hF le_rfl,prior_stop c hF]
  have h₁ : 0 ≤ B.pulse c ξ := Real.sqrt_nonneg _
  exact ⟨(B.le_peak c ξ (S.le ξ)).trans_lt ((le_add_of_nonneg_right h₁).trans_lt h),
    pow_lt_pow_left₀ ((le_add_of_nonneg_left (B.peak_nonneg c ξ)).trans_lt h) h₁ two_ne_zero⟩

theorem Checked.path (h : Checked B m J Λ δ u) (hF : B.F = fun _ => 1)
    (U : Mark R) {k : ℕ} (hk : k < S.time ξ) :
    ‖B.path (weight B.site m J Λ U) k ξ‖ ≤ u * width δ U := by
  rw [← before_eq _ hF hk.le]
  exact (h ξ k hk (hk.trans_le (S.le ξ)) U).1.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
