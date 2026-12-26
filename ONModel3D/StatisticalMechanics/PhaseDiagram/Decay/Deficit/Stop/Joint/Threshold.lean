module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Guard

/-! The finite list of simultaneous moment bounds and the stopping probability,
positive/controller.md (3), (5). The moments themselves may have different orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report
open Schatten (live clock)
open scoped Classical

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} {G : Record K → Ω → ℝ}
  {δ : ℝ} {inner shelter : ℕ → Record K → Prop}

/-- All thresholds are checked just before the step is taken. -/
def allow (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (δ : ℝ) (inner shelter : ℕ → Record K → Prop) (k : ℕ) (ξ : Record K) : Prop :=
  k < K ∧ Exterior P q μ G δ k ξ ∧ inner k ξ ∧ shelter k ξ

theorem guard (hi : ∀ k, Known k (inner k)) (hs : ∀ k, Known k (shelter k))
    (hg : ∀ i ξ, P.gain i ξ ≤ 1/4) (hπ : 7/8 ≤ P.total q μ G) (hδ : 0 < δ) :
    Guard P q μ G δ (allow P q μ G δ inner shelter) := by
  refine ⟨fun k ξ ξ' h => ?_,fun k ξ hl => ⟨(hl k le_rfl).1,(hl k le_rfl).2.1⟩,hg,hπ,hδ⟩
  simp only [allow,known_exterior P q μ G δ k ξ ξ' h,hi k ξ ξ' h,hs k ξ ξ' h]

/-- A simultaneous bound at the stop. A component with two strong labels has degree two. -/
structure Threshold (ι : Type) (K : ℕ) where
  X : ι → Record K → ℝ
  order : ι → ℝ
  degree : ι → ℕ
  scale : ι → ℝ
  level : ι → ℝ
  nonneg : ∀ i ξ, 0 ≤ X i ξ
  positive : ∀ i, 0 < order i
  degree_ne : ∀ i, degree i ≠ 0
  scale_pos : ∀ i, 0 < scale i
  level_pos : ∀ i, 0 < level i

namespace Threshold

variable {ι : Type} [Fintype ι] (W : Threshold ι K) (T : Schatten.Tree (Record K))

/-- Every stopped component has its provisional moment bound. -/
def Bounded (B : ℝ) : Prop :=
  ∀ i, T.moment (W.order i) (W.X i) ≤ B ^ (W.degree i) * W.scale i

/-- Each estimate may assume all the provisional bounds before improving one of them. -/
def Improves (ε : ℝ) : Prop :=
  ∀ B ≥ (1:ℝ), W.Bounded T B → ∀ i,
    T.moment (W.order i) (W.X i) ≤ ε * B ^ (W.degree i) * W.scale i

/-- The sum of the bounds after applying Markov's inequality. -/
def cost (ε : ℝ) : ℝ := ∑ i, (ε * W.scale i / W.level i) ^ W.order i

theorem close {ε : ℝ} (hε : ε < 1) (h : W.Improves T ε) :
    (∀ i, T.moment (W.order i) (W.X i) ≤ ε * W.scale i) ∧
    Row.prob T (fun ξ => ∃ i, W.level i ≤ W.X i ξ) ≤ W.cost ε := by
  have ht (i) : T.moment (W.order i) (W.X i) ≤ ε * W.scale i :=
    Schatten.absorb W.degree_ne (fun i => T.moment_nonneg (W.order i) (W.X i))
      W.scale_pos hε h i
  refine ⟨ht,Schatten.prob_reach_le T W.positive W.nonneg W.level_pos (a := fun i =>
    ε * W.scale i / W.level i) fun i => ?_⟩
  rw [div_mul_cancel₀ _ (W.level_pos i).ne']
  exact ht i

end Threshold

variable [IsProbabilityMeasure μ] (h : Keeping P q pass g) (hq : Regular q μ)

/-- The first violation triggers one of the thresholds. A failure of the row estimate may
only occur on the exterior exceptional set if every interior test has passed so far. -/
theorem joint_stop (hi : ∀ k, Known k (inner k))
    (b : Guard P q μ (g K) δ (allow P q μ (g K) δ inner shelter))
    {bad : Record K → ℝ} (hbad : ∀ ξ, bad ξ = 0 ∨ bad ξ = 1)
    (hs : ∀ ξ, bad ξ = 0 → ∀ k < K,
      (∀ l ≤ k, Exterior P q μ (g K) δ l ξ ∧ inner l ξ) → shelter k ξ)
    {ι : Type} [Fintype ι] (W : Threshold ι K)
    (ht : ∀ ξ, ¬ inner (clock (allow P q μ (g K) δ inner shelter) K ξ) ξ →
      ∃ i, W.level i ≤ W.X i ξ)
    {ε : ℝ} (hε : ε < 1) (hc : W.Improves (b.system h hq).chance.tree ε) :
    P.mean q μ (fun ξ => if ∀ k < K, live (allow P q μ (g K) δ inner shelter) k ξ then 0 else 1) ≤
      (8 + 2/δ) * P.total q μ (fun ξ ω => 1 - g K ξ ω) + P.mean q μ bad + 2 * W.cost ε := by
  refine (b.loss_le h hq (bad := bad) (fun ξ => by
    rcases hbad ξ with h | h <;> simp [h]) hi ?_ ht).trans ?_
  · intro k hk ξ ht' he hi'
    rcases hbad ξ with h₀ | h₀
    · exfalso
      let act := allow P q μ (g K) δ inner shelter
      have h₁ : clock act K ξ < K := ht'.trans_lt hk
      have h₂ := clock_fails h₁
      rw [ht'] at h₂
      refine h₂ ⟨hk,he,hi',hs ξ h₀ k hk fun l hl => ?_⟩
      rcases hl.eq_or_lt with rfl | hl
      · exact ⟨he,hi'⟩
      · have h₃ : act l ξ := (clock_lt_iff.mp (hl.trans_eq ht'.symm)).2 l le_rfl
        exact ⟨h₃.2.1,h₃.2.2.1⟩
    · exact h₀.ge
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (W.close _ hε hc).2 zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
