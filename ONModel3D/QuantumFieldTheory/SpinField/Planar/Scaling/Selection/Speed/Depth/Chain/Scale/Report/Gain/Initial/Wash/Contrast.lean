module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Chance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Thin.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The words on which one of two laws exceeds the other by a given
contrast. Such an event is invariant under the common flip, and an
upper bound of its likelihood ratio turns into an upper bound of its
mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical Finset MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (record)
open Recovery.Letter (Sensor Word)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {S : Finset Site} {p q : Letters A} {s t E : ℝ}

/-- Words with a contrast above t in favor of the first law. -/
def tilted (p q : Letters A) (S : Finset Site) (t : ℝ) : Set (↥S → A) :=
  {y | t < contrast (entries p S y) (entries q S y)}

omit [Fintype A] in
private theorem entries_nonneg (p : Letters A) (y : ↥S → A) : 0 ≤ entries p S y :=
  measureReal_nonneg

private theorem half_sum (p q : Letters A) (Γ : Set (↥S → A)) :
    (∑ y with y ∈ Γ, (entries p S y + entries q S y)/2) = (chance p S Γ + chance q S Γ)/2 := by
  rw [← sum_div,sum_add_distrib]
  rfl

theorem tilted_cost (ht : 0 < t) (ht' : t ≤ 1) (hs : s ≤ t/2)
    (h : chance p S (tilted p q S t) ≤ Real.exp s * chance q S (tilted p q S t) + E) :
    (chance p S (tilted p q S t) + chance q S (tilted p q S t))/2 ≤ t⁻¹*E := by
  let a := chance p S (tilted p q S t)
  let b := chance q S (tilted p q S t)
  have hb : 0 ≤ b := chance_nonneg q _
  have ha : 0 ≤ a := chance_nonneg p _
  have hab : (1+t)*b ≤ (1-t)*a := by
    unfold a b chance
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hc : t < contrast (entries p S y) (entries q S y) := (mem_filter.mp hy).2
    unfold contrast at hc
    rcases (add_nonneg (entries_nonneg p y) (entries_nonneg q y)).eq_or_lt with h₀ | h₀
    · rw [← h₀,div_zero] at hc
      exact False.elim (hc.not_gt ht)
    rw [lt_div_iff₀ h₀] at hc
    linarith only [hc]
  have he : Real.exp s ≤ 1+t := (Real.exp_le_exp.mpr hs).trans (exp_half ht.le ht')
  have h₁ : t*a ≤ E := by
    have := mul_le_mul_of_nonneg_right he hb
    linarith only [this,hab,h]
  have h₂ : b ≤ a := by nlinarith only [hab,ha,hb,ht]
  change (a+b)/2 ≤ t⁻¹*E
  rw [inv_mul_eq_div,le_div_iff₀ ht]
  nlinarith only [h₁,h₂,ht]

omit [Fintype A] in
private theorem tilted_abs {y : ↥S → A} (h : y ∈ tilted p q S t) :
    t < |contrast (entries p S y) (entries q S y)| := lt_of_lt_of_le h (le_abs_self _)

private theorem contrast_symm (a b : ℝ) : contrast b a = -contrast a b := by
  unfold contrast
  rw [← neg_div,neg_sub,add_comm]

theorem tilted_le (p q : Letters A) (S : Finset Site) (t : ℝ) :
    (chance p S (tilted p q S t) + chance q S (tilted p q S t))/2 ≤
      badMass (record p q S) t := by
  rw [← half_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr
    ⟨mem_univ _,tilted_abs (mem_filter.mp hy).2⟩) fun y _ _ =>
      div_nonneg (add_nonneg (entries_nonneg p y) (entries_nonneg q y)) zero_le_two

theorem badMass_symm (p q : Letters A) (S : Finset Site) (t : ℝ) :
    badMass (record p q S) t = badMass (record q p S) t := by
  refine sum_congr (filter_congr fun y _ => ?_) fun y _ => ?_
  · change t < |contrast (entries p S y) (entries q S y)| ↔
      t < |contrast (entries q S y) (entries p S y)|
    rw [contrast_symm,abs_neg]
  · exact congrArg (·/2) (add_comm _ _)

theorem badMass_sides (p q : Letters A) (S : Finset Site) (t : ℝ) :
    badMass (record p q S) t ≤ (chance p S (tilted p q S t) + chance q S (tilted p q S t))/2 +
      (chance q S (tilted q p S t) + chance p S (tilted q p S t))/2 := by
  let f (y : ↥S → A) := (entries p S y + entries q S y)/2
  have hn (y : ↥S → A) : 0 ≤ f y :=
    div_nonneg (add_nonneg (entries_nonneg p y) (entries_nonneg q y)) zero_le_two
  let U := univ.filter fun y : ↥S → A => y ∈ tilted p q S t
  let V := univ.filter fun y : ↥S → A => y ∈ tilted q p S t
  have hs : (univ.filter fun y : ↥S → A =>
      t < |contrast (entries p S y) (entries q S y)|) ⊆ U ∪ V := by
    intro y hy
    rw [mem_union]
    rcases lt_abs.mp (mem_filter.mp hy).2 with h | h
    · exact .inl (mem_filter.mpr ⟨mem_univ y,h⟩)
    refine .inr (mem_filter.mpr ⟨mem_univ y,?_⟩)
    change t < contrast (entries q S y) (entries p S y)
    rwa [contrast_symm]
  have h₁ : badMass (record p q S) t ≤ ∑ y ∈ U ∪ V, f y :=
    sum_le_sum_of_subset_of_nonneg hs fun y _ _ => hn y
  have h₂ := sum_union_inter (s₁ := U) (s₂ := V) (f := f)
  have h₃ : 0 ≤ ∑ y ∈ U ∩ V, f y := sum_nonneg fun y _ => hn y
  have h₄ : ∑ y ∈ U, f y = _ := half_sum p q (tilted p q S t)
  have h₅ : ∑ y ∈ V, f y = _ := half_sum p q (tilted q p S t)
  rw [add_comm (chance q S (tilted q p S t))]
  linarith only [h₁,h₂,h₃,h₄,h₅]

omit [Fintype A] in
theorem tilted_flip {e : A ≃ A} {N : ℕ}
    (hp : ∀ y : Word A N, entries p (box N) (fun i => e (y i)) = entries p (box N) y)
    (hq : ∀ y : Word A N, entries q (box N) (fun i => e (y i)) = entries q (box N) y)
    (t : ℝ) (y : Word A N) :
    (fun i => e (y i)) ∈ tilted p q (box N) t ↔ y ∈ tilted p q (box N) t := by
  change t < contrast (entries p (box N) (fun i => e (y i))) (entries q (box N) fun i => e (y i)) ↔ _
  rw [hp,hq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
