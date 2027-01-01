module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
import Mathlib.Tactic.Linarith

/-! Orthogonality of sign choices cancels all repeated assignments of the test indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open Finset
open scoped Classical
variable {n : ℕ}

def polarity (b : Bool) : ℝ := if b then 1 else -1

def phase (e : Fin n → Bool) : ℝ := ∏ i, polarity (e i)

private def toggle (j : Fin n) (e : Fin n → Bool) := Function.update e j (!e j)

private theorem twice (j : Fin n) : Function.Involutive (toggle j) := by
  intro e
  ext i
  by_cases h : i = j <;> simp [toggle,h]

private theorem reverse (e : Fin n → Bool) (j : Fin n) : phase (toggle j e) = -phase e := by
  have he : (∏ i ∈ univ.erase j, polarity (toggle j e i)) =
      ∏ i ∈ univ.erase j, polarity (e i) :=
    prod_congr rfl fun i hi => by rw [toggle,Function.update_of_ne (mem_erase.mp hi).1]
  have hj : polarity (toggle j e j) = -polarity (e j) := by
    rw [toggle,Function.update_self]
    cases e j <;> simp [polarity]
  unfold phase
  rw [← mul_prod_erase _ _ (mem_univ j),he,hj,neg_mul,
    mul_prod_erase univ (fun i => polarity (e i)) (mem_univ j)]

private def weight (a : Fin n → Fin n) := ∑ e, phase e * phase (e ∘ a)

private theorem absent {a : Fin n → Fin n} (h : ¬ Function.Surjective a) : weight a = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  have he (e : Fin n → Bool) : toggle j e ∘ a = e ∘ a := by
    funext i
    exact Function.update_of_ne (show a i ≠ j from fun hi => hj ⟨i,hi⟩) _ _
  have hn : weight a = - weight a := by
    unfold weight
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (twice j).toPerm _ _ fun e => ?_
    change _ = -(phase (toggle j e) * phase (toggle j e ∘ a))
    rw [reverse,he,neg_mul,neg_neg]
  exact eq_zero_of_neg_eq hn.symm

private theorem full {a : Fin n → Fin n} (h : Function.Surjective a) : 0 < weight a := by
  let σ := Equiv.ofBijective a ((Fintype.bijective_iff_surjective_and_card a).mpr ⟨h,rfl⟩)
  unfold weight
  apply sum_pos _ univ_nonempty
  intro e _
  rw [show phase (e ∘ a) = phase e from σ.prod_comp fun i => polarity (e i)]
  apply mul_self_pos.mpr
  exact prod_ne_zero_iff.mpr fun i _ => by cases e i <;> simp [polarity]

private theorem factor (X : (Fin n → Fin n) → ℝ)
    (h : ∀ σ : Equiv.Perm (Fin n), X σ = X id) :
    (∑ e : Fin n → Bool, phase e * ∑ a, phase (e ∘ a) * X a) =
      (∑ a : Fin n → Fin n, weight a) * X id := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul]
  by_cases ha : Function.Surjective a
  · exact congrArg (weight a * ·)
      (h (Equiv.ofBijective a ((Fintype.bijective_iff_surjective_and_card a).mpr ⟨ha,rfl⟩)))
  change weight a * X a = _
  rw [absent ha,zero_mul,zero_mul]

theorem polarize {X Y : (Fin n → Fin n) → ℝ}
    (hx : ∀ σ : Equiv.Perm (Fin n), X σ = X id)
    (hy : ∀ σ : Equiv.Perm (Fin n), Y σ = Y id)
    (h : ∀ e : Fin n → Bool, (∑ a, phase (e ∘ a) * X a) = ∑ a, phase (e ∘ a) * Y a) :
    X id = Y id := by
  have hp : 0 < ∑ a : Fin n → Fin n, weight a := by
    refine sum_pos' (fun a _ => ?_) ⟨id,mem_univ _,full Function.surjective_id⟩
    by_cases ha : Function.Surjective a
    · exact (full ha).le
    exact (absent ha).symm.le
  apply mul_left_cancel₀ hp.ne'
  rw [← factor X hx,← factor Y hy]
  exact sum_congr rfl fun e _ => congrArg (phase e * ·) (h e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
