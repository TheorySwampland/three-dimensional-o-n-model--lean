module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Small
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Reply
import Mathlib.Tactic.Linarith

/-! The low orders of a stopped walk. While the frozen second and third cumulants stay below
the thresholds up to the stopping time, their changes with one restricted slot have small moments
in the stopped law. positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten MeasureTheory
open Report (Record)

namespace Stop

/-- The second and third cumulants of a stopped walk. The numbers `b₂`, `b₃` bound the frozen
tables one step before the stop, `d₁`, `d₂` the errors of the replies, `κ₂`, `κ₃` the start with
the restricted slot, and `A` the fourth cumulants with the restricted slot. -/
theorem low_order (r : ℕ) (hr : 1 ≤ r) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype V]
      [DecidableEq V] {K m N : ℕ} {T : Walk μ K} (S : Stop T) {Q : V → Ω → ℝ}
      (hQ : ∀ x, Walk.Tame μ (Q x)) {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ},
      Sweep step start → (∀ x u, (step (x,u)).val < start x u + N) →
      ∀ {γ : Fin K → Record K → ℝ} {v : Fin K → Record K → Ω → ℝ},
      (∀ k ξ, Walk.Tame μ (v k ξ)) →
      (∀ k ξ ω, T.signal k ξ ω = γ k ξ * Q (step.symm k).1 ω + v k ξ ω) →
      (∀ k ξ, γ k ξ ^ 2 ≤ l / m) → ∀ (I : V → Prop) {b₂ b₃ d₁ d₂ κ₂ κ₃ A : ℝ},
      0 ≤ b₂ → 0 ≤ b₃ → 0 ≤ d₁ → 0 ≤ d₂ → 0 ≤ κ₂ → 0 ≤ κ₃ → 0 ≤ A →
      b₂ + d₁ ≤ ε₀ → b₃ + d₂ ≤ ε₀ →
      (∀ ξ, root (fun u => norm 4 (((S.path hQ ξ).cut (S.time ξ - 1) (Nat.sub_le _ _)).frozenTwo
        fun x => start x u)) ≤ b₂) →
      (∀ ξ, root (fun u => norm 4 (((S.path hQ ξ).cut (S.time ξ - 1) (Nat.sub_le _ _)).frozenThree
        fun x => start x u)) ≤ b₃) →
      (∀ ξ, errOne (S.path hQ ξ) m (S.first Q v ξ) (4*l) N (fun _ => True) ≤ d₁) →
      (∀ ξ, errTwo (S.path hQ ξ) m (S.second Q v ξ) (4*l) N (fun _ => True) ≤ d₂) →
      (∀ ξ, norm 4 (keep (fun _ y => I y) (Matrix.of ((S.path hQ ξ).two 0))) ≤ κ₂) →
      (∀ ξ, startThree (S.path hQ ξ) I ≤ κ₃) →
      (∀ t, S.chance.tree.moment (4*r) (fun ξ => norm 2 (keep (fun p _ => I p.2)
        (S.fourRows Q (fun k => (step.symm k).1) γ ξ fun x => start x t))) ≤ A) →
      let a₁ := S.chance.tree.moment (4*r) fun ξ => errOne (S.path hQ ξ) m (S.first Q v ξ) (4*l) N I
      let a₂ := S.chance.tree.moment (4*r) fun ξ => errTwo (S.path hQ ξ) m (S.second Q v ξ) (4*l) N I
      let a₃ := S.chance.tree.moment (4*r) fun ξ => norm 2 (keep (fun p _ => I p.2)
        (S.thirdRows Q v ξ))
      let e := b₂ + b₃ + d₁ + d₂
      S.chance.tree.moment (4*r) (fun ξ => gapThree (S.path hQ ξ) start I) ≤
        C * (A + a₃ + e * (κ₂ + κ₃ + a₁ + a₂)) ∧
      S.chance.tree.moment (4*r) (fun ξ => gapTwo (S.path hQ ξ) start I) ≤
        C * (A + a₃ + κ₃ + a₂ + e * (κ₂ + κ₃ + a₁ + a₂)) := by
  obtain ⟨C,ε₀,hC,hε₀,h⟩ := Low.low_order r hr (show (0:ℝ) < 1/4 by norm_num) (4*l)
  set L := √2 * √(4*l)
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)
  refine ⟨C * (2 * (1 + L)), ε₀ / (1 + L), by positivity, by positivity,
    fun {Ω V} _ {μ} _ _ {K m N T} S {Q} hQ {step start} hS hN {γ v} hv hs hg I
      {b₂ b₃ d₁ d₂ κ₂ κ₃ A} p₂ p₃ q₁ q₂ k₂ k₃ hA s₁ s₂ H₂ H₃ D₁ D₂ K₂ K₃ F₄ => ?_⟩
  intro a₁ a₂ a₃ e
  have hF := S.family hQ step start hS hN hv hs hl hg
  have hr' : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hL1 : 0 < 1 + L := by linarith
  rw [le_div_iff₀ hL1] at s₁ s₂
  have hτ (ξ : Record K) : (S.path hQ ξ).τ ≤ S.time ξ - 1 + 1 := by
    change S.time ξ ≤ _; omega
  have r₁ (ξ : Record K) (t : Fin m) := rowOne_small (hF.observed ξ) (Nat.sub_le _ _) (hτ ξ)
    (H₂ ξ) (D₁ ξ) t
  have r₂ (ξ : Record K) (t : Fin m) := rowTwo_small (hF.observed ξ) (Nat.sub_le _ _) (hτ ξ)
    (H₃ ξ) (D₂ ξ) t
  have hx₁ : L * b₂ + d₁ ≤ (b₂ + d₁) * (1 + L) := by nlinarith [mul_nonneg hL q₁]
  have hx₂ : L * b₃ + d₂ ≤ (b₃ + d₂) * (1 + L) := by nlinarith [mul_nonneg hL q₂]
  have ha₃ : 0 ≤ a₃ := S.chance.tree.moment_nonneg _ _
  have ha₁ : 0 ≤ a₁ := S.chance.tree.moment_nonneg _ _
  have ha₂ : 0 ≤ a₂ := S.chance.tree.moment_nonneg _ _
  have hq (t : Fin m) : S.chance.tree.moment (4*r) (fun ξ => norm 2 (keep (fun p _ => I p.2)
      (rowsThree (S.path hQ ξ) fun x => start x t))) ≤ 2 * (A + a₃) := by
    have h1 := moment_four (T := S.chance.tree) hr' (X := fun ξ => norm 2 (keep (fun p _ => I p.2)
      (rowsThree (S.path hQ ξ) fun x => start x t))) (Y := fun ξ => norm 2 (keep (fun p _ => I p.2)
        (S.fourRows Q (fun k => (step.symm k).1) γ ξ fun x => start x t)))
      (Z := fun ξ => norm 2 (keep (fun p _ => I p.2) (S.thirdRows Q v ξ))) (W := fun _ => 0)
      (U := fun _ => 0) (a := 2) (b := 2) (c := 0) (d := 0) (e := 0) zero_le_two zero_le_two
      le_rfl le_rfl le_rfl (fun ξ => norm_nonneg 2 _) fun ξ => by
        have h2 := S.rowsThree_le hQ hv hs I (fun x => start x t) ξ
        linarith
    have h3 := F₄ t
    simp only [zero_mul, add_zero] at h1
    change _ ≤ 2 * _ + 2 * a₃ at h1
    linarith
  have h1 := h S.chance.tree_regular S.chance.is_noise hF I (ε₁ := L * b₂ + d₁) (ε₃ := L * b₃ + d₂)
    (by positivity) (hx₁.trans s₁) (by positivity) (hx₂.trans s₂) k₂ k₃
    (show 0 ≤ 2 * (A + a₃) by positivity) r₁ r₂ K₂ K₃ hq
  have hS' : 0 ≤ κ₂ + κ₃ + a₁ + a₂ := by positivity
  have hsum : (L * b₂ + d₁) + (L * b₃ + d₂) ≤ 2 * (1 + L) * e := by
    have : 0 ≤ e * (1 + L) := by positivity
    have h2 : (L * b₂ + d₁) + (L * b₃ + d₂) ≤ e * (1 + L) := by simp only [e]; linarith
    linarith
  have h2 := mul_le_mul_of_nonneg_right hsum hS'
  have h3 : 0 ≤ L * (A + a₃) := by positivity
  have h4 : 0 ≤ κ₃ + a₂ := by positivity
  have h5 : 0 ≤ L * (κ₃ + a₂) := by positivity
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    linarith
  · rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    linarith

end Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
