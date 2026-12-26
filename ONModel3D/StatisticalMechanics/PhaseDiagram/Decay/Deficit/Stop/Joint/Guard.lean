module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Absorb

/-! The joint exterior stop. Interior conditions may check low orders, matrix bounds or any
other quantities known before the step, positive/controller.md and positive/single.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open Schatten (clock live)

variable {K : ℕ} {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} {G : Record K → Ω → ℝ}
  {δ : ℝ} {act : ℕ → Record K → Prop}

/-- The part of the stopping rule independent of all matrix estimates. -/
structure Guard (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (G : Record K → Ω → ℝ) (δ : ℝ) (act : ℕ → Record K → Prop) : Prop where
  known : ∀ k, Known k (act k)
  exterior : ∀ k ξ, live act k ξ → k < K ∧ Exterior P q μ G δ k ξ
  small : ∀ i ξ, P.gain i ξ ≤ 1/4
  prior : 7/8 ≤ P.total q μ G
  pos : 0 < δ

namespace Guard

variable (u : Guard P q μ G δ act)
include u in
theorem half (k : ℕ) (ξ : Record K) (hl : live act k ξ) :
    1/2 ≤ P.cond q μ k G ξ :=
  le_trans (by norm_num) (u.exterior k ξ hl).2.1

variable [IsProbabilityMeasure μ] (h : Keeping P q pass g) (hq : Regular q μ)
  (b : Guard P q μ (g K) δ act)

/-- The tree with the drift of the kept law until the common stopping time. -/
def system (b : Guard P q μ (g K) δ act) : Low.Stop (h.walk hq) :=
  stop _ act b.known
    (fun ξ i hi => (protected_step h hq (b.small i ξ) (b.exterior i ξ hi).2.1).2)
    (fun ξ => by rw [walk_start h hq]; linarith [b.prior])

include b h hq in
theorem terminal (ξ : Record K) :
    1/2 ≤ P.cond q μ (clock act K ξ) (g K) ξ := by
  rcases Schatten.clock_pred (act := act) (k := K) (ω := ξ) with hz | ⟨i,hi,hl,ht⟩
  · rw [hz,← P.total_eq hq]
    linarith [b.prior]
  · rw [ht]
    exact (protected_step h hq (b.small ⟨i,hi⟩ ξ) (b.exterior i ξ hl).2.1).1

theorem transfer {X : Record K → ℝ} (hX : At (clock act K) X) (h0 : ∀ ξ, 0 ≤ X ξ) :
    P.mean q μ X ≤ 2 * (b.system h hq).chance.tree.mean X :=
  mean_le_stopped h hq (b.system h hq) (known_time b.known K) (b.terminal h hq) hX h0

theorem step {i : ℕ} {ξ : Record K} :
    i < (b.system h hq).time ξ ↔ live act i ξ :=
  clock_lt_iff.trans ⟨And.right,fun hi => ⟨(b.exterior i ξ hi).1,hi⟩⟩

theorem budget (ξ : Record K) (i : ℕ) (hi : i < (b.system h hq).time ξ) :
    Exterior P q μ (g K) δ i ξ :=
  (b.exterior i ξ ((b.step h hq).mp hi)).2

theorem energy (ξ : Record K) :
    ∑ i : Fin K with i.val < (b.system h hq).time ξ,
      (h.walk hq).mean i.val ξ (fun ω => P.keepDrift q (g K) i ξ ω ^ 2) ≤ 2 * δ :=
  energy_bound h hq (b.system h hq) b.pos.le (b.budget h hq ξ)

theorem shift (ξ : Record K) :
    ∑ i, (b.system h hq).shiftSize (P.keepDrift q (g K)) i ξ ^ 2 ≤ 2 * δ :=
  shift_bound h hq (b.system h hq) b.pos.le (b.budget h hq ξ)

theorem wide (i : Fin K) (ξ : Record K) (hi : i.val < (b.system h hq).time ξ) :
    (h.walk hq).wide i.val ξ (fun _ => 1) ≤ 2 :=
  wide_one h hq i.isLt.le (b.half i ξ ((b.step h hq).mp hi))

open scoped Classical in
/-- An interior violation at the first failed step can be charged in the stopped law. Other
exceptions are charged in the original law. -/
theorem loss_le {bad : Record K → ℝ} (hbad : ∀ ξ, 0 ≤ bad ξ)
    {inner : ℕ → Record K → Prop} (hi : ∀ k, Known k (inner k))
    (hf : ∀ k < K, ∀ ξ, clock act K ξ = k → Exterior P q μ (g K) δ k ξ →
      inner k ξ → 1 ≤ bad ξ)
    {E : Record K → Prop} (he : ∀ ξ, ¬ inner (clock act K ξ) ξ → E ξ) :
    P.mean q μ (fun ξ => if ∀ k < K, live act k ξ then 0 else 1) ≤
      (8 + 2/δ) * P.total q μ (fun ξ ω => 1 - g K ξ ω) + P.mean q μ bad +
        2 * Row.prob (b.system h hq).chance.tree E := by
  let out (ξ : Record K) := if ∃ k ≤ K, ¬ Exterior P q μ (g K) δ k ξ then (1:ℝ) else 0
  let f (ξ : Record K) := if inner (clock act K ξ) ξ then (0:ℝ) else 1
  have hf' : At (clock act K) f := by
    intro k ξ ξ' ht hs
    have ht' := at_clock b.known K k ξ ξ' ht hs
    simp only [f,← ht',ht,hi k ξ ξ' hs]
  have h₁ : P.mean q μ f ≤ 2 * Row.prob (b.system h hq).chance.tree E := by
    refine (b.transfer h hq hf' fun ξ => by simp only [f]; split_ifs <;> norm_num).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [Schatten.Tree.mean,Row.prob_eq,sum_filter]
    refine sum_le_sum fun ξ _ => ?_
    have hp := ((b.system h hq).chance.tree.pos ξ).le
    by_cases hx : inner (clock act K ξ) ξ
    · simp only [f,ite_eq_left hx,mul_zero]
      split_ifs
      exacts [hp,le_rfl]
    · simp only [f,ite_eq_right hx,mul_one,ite_eq_left (he ξ hx),le_refl]
  refine (P.mean_le_mean (Y := fun ξ => out ξ + bad ξ + f ξ) hq fun ξ => ?_).trans ?_
  · have h₂ : 0 ≤ out ξ := by simp only [out]; split_ifs <;> norm_num
    have h₃ : 0 ≤ f ξ := by simp only [f]; split_ifs <;> norm_num
    have h₄ := hbad ξ
    split_ifs with h₅
    · positivity
    have ht : clock act K ξ < K := lt_of_le_of_ne Schatten.clock_le (mt clock_full.mp h₅)
    by_cases ho : Exterior P q μ (g K) δ (clock act K ξ) ξ
    · by_cases hx : inner (clock act K ξ) ξ
      · linarith [hf _ ht ξ rfl ho hx]
      · have : f ξ = 1 := ite_eq_right hx
        linarith
    · have : out ξ = 1 := ite_eq_left ⟨_,ht.le,ho⟩
      linarith
  · rw [P.mean_add_mean,P.mean_add_mean]
    exact add_le_add (add_le_add (exterior_loss h hq b.pos) le_rfl) h₁

end Guard

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
