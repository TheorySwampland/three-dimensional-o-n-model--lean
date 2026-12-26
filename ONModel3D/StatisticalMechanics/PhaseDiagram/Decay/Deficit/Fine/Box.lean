module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Portion

/-! Mixed differences in a product of boxes of the same size. The estimate
allows a fixed translation of each slot before evaluating the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : Finset ι} {d : ι → ℕ}
  {z o : ι → Site} {K L B : ℝ} {n : ℕ} {X : Finset (ι → Site)} {F : (ι → Site) → (ι → Site) → ℝ}

/-- Sum the position price over all values of the discrete choices. -/
theorem box_on (h : Budget K n) (hr : 1 ≤ Fintype.card ι) (hr' : Fintype.card ι ≤ n)
    (hL : 1 ≤ L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hp : ∀ x ∈ X, OnChoices ((n:ℝ)^20) L B D d x z (F x)) :
    ∑ x ∈ X, (mixed D (F x) x z)^2 ≤ (n:ℝ)^(214*Fintype.card ι) *
      B^2 * L^(3*Fintype.card ι) * rate D L d (1/16000000) := by
  classical
  let I := D.powerset ×ˢ D.powerset
  let P (w : Finset ι × Finset ι) (y : ι → Site) :=
    Portion ((n:ℝ)^20) L D d y z (F y) w.1 w.2
  have hs (w : Finset ι × Finset ι) (_ : w ∈ I) : ∑ x ∈ X with P w x, (mixed D (F x) x z)^2 ≤
      (2^Fintype.card ι * B)^2 * ((n:ℝ)^(209*Fintype.card ι) * L^(3*Fintype.card ι)) *
      rate (active ((n:ℝ)^20) L D d) L d (1/16000000) :=
    portion_on h hr hr' hL hd hz (fun x h => hx x (mem_filter.mp h).1)
      (fun x h => hp x (mem_filter.mp h).1)
      (T := w.1) (U := w.2) (fun _ h => (mem_filter.mp h).2)
  refine (cover (f := fun y => (mixed D (F y) y z)^2) (fun _ _ => sq_nonneg _)
    (fun _ _ => exists_portion _ _ _ _ _ _ _) hs).trans ?_
  have hn : 2 ≤ (n:ℝ) := by linarith [h.base]
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hn (Fintype.card ι)
  have hI : (#I:ℝ) ≤ (n:ℝ)^Fintype.card ι * (n:ℝ)^Fintype.card ι := by
    rw [card_product,card_powerset]
    push_cast
    have h' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_univ D)).trans h₂
    exact mul_self_le_mul_self (by positivity) h'
  have hg := rate_nonneg (D := active ((n:ℝ)^20) L D d) (θ := 1/16000000) (d := d)
    (zero_le_one.trans hL)
  rw [mul_pow ((2:ℝ)^Fintype.card ι) B 2]
  refine (mul_le_mul hI (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg B)) (by positivity))
    (active_rate (D := D) (d := d) (L := L) hn' (fun i hi => (hd i hi).2)) hg (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_comm 214 (Fintype.card ι),mul_comm 209 (Fintype.card ι),pow_mul,pow_mul]
  ring

theorem box_sum (h : Budget K n) (hr : 1 ≤ Fintype.card ι) (hr' : Fintype.card ι ≤ n)
    (hL : 1 ≤ L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hp : ∀ x ∈ X, Pointwise ((n:ℝ)^20) L B (F x))
    (ha : ∀ x ∈ X, ∀ V ⊆ D, Across ((n:ℝ)^20) L (shifted x z V)) :
    ∑ x ∈ X, (mixed D (F x) x z)^2 ≤ (n:ℝ)^(214*Fintype.card ι) *
      B^2 * L^(3*Fintype.card ι) * rate D L d (1/16000000) :=
  box_on h hr hr' hL hd hz hx (fun x h => (hp x h).onChoices (ha x h))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
