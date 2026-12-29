module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Shift
import Mathlib.Tactic.Linarith

/-! Pack a cube with disjoint translates of the first-component
sensor. Copies of the exterior field can overlap freely. The construction
uses the sup norm, as in the hard annulus estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Packing

open Critical
open Collision (Window)
open QFTInfra.Foundation (Point)

abbrev Label (n : ℕ) := Fin 3 → Fin n

variable {n : ℕ} {f b : RealTest}

def center (i : Label n) : Point 2 := fun k => 8 * ((i k).val : ℝ)

theorem norm_center (i : Label n) : ‖center i‖ ≤ 8*n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (8:ℝ)*n)).mpr fun k => ?_
  rw [center,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (i k).isLt.le) (by norm_num)

private theorem same {i j : Label n} {x : Point 2} (hi : ‖x - center i‖ ≤ 2)
    (hj : ‖x - center j‖ ≤ 2) : i = j := by
  have he : ‖center i - center j‖ ≤ 4 := by
    have h := (norm_sub_le (x - center j) (x - center i)).trans (add_le_add hj hi)
    rw [sub_sub_sub_cancel_left] at h
    exact h.trans_eq (by norm_num)
  funext k
  apply Fin.ext
  have hk := (norm_le_pi_norm (center i - center j) k).trans he
  rw [Pi.sub_apply,center,center,Real.norm_eq_abs] at hk
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk
  have h₃ : (i k).val < (j k).val + 1 := by
    exact_mod_cast (show ((i k).val:ℝ) < ((j k).val:ℝ) + 1 by linarith only [h₂])
  have h₄ : (j k).val < (i k).val + 1 := by
    exact_mod_cast (show ((j k).val:ℝ) < ((i k).val:ℝ) + 1 by linarith only [h₁])
  exact le_antisymm (Nat.le_of_lt_succ h₃) (Nat.le_of_lt_succ h₄)

def pile (n : ℕ) (f : RealTest) : RealTest := ∑ i : Label n, shifted (center i) f

theorem pile_apply (n : ℕ) (f : RealTest) (x : Point 2) :
    pile n f x = ∑ i : Label n, f (x - center i) := by
  classical
  unfold pile
  induction (Finset.univ : Finset (Label n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact congrArg (f (x-center i) + ·) ih

theorem pile_window (n : ℕ) (hf : Window f) : Window (pile n f) := by
  classical
  unfold pile
  induction (Finset.univ : Finset (Label n)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_window
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sum_window (shifted_window _ hf) ih

theorem pile_upper (n : ℕ) (hl : ∀ x, f x ≤ 1) (hi : ∀ x, 2 < ‖x‖ → f x = 0)
    (x : Point 2) : pile n f x ≤ 1 := by
  rw [pile_apply]
  by_cases he : ∃ i : Label n, ‖x - center i‖ ≤ 2
  · obtain ⟨i,hi'⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h =>
      hi _ (lt_of_not_ge fun h' => h (same h' hi')))]
    exact hl _
  · rw [Finset.sum_eq_zero (fun i _ => hi _ (lt_of_not_ge fun h => he ⟨i,h⟩))]
    exact zero_le_one

theorem pile_lower (hb : Window b) (i : Label n) (x : Point 2) :
    shifted (center i) b x ≤ pile n b x := by
  rw [shifted_apply,pile_apply]
  exact Finset.single_le_sum (f := fun j : Label n => b (x - center j))
    (fun _ _ => hb.2 _) (Finset.mem_univ i)

theorem inside (hn : 0 < n) (hi : ∀ x, 2 < ‖x‖ → f x = 0)
    (x : Point 2) (hx : 10*n < ‖x‖) : pile n f x = 0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [pile_apply]
  refine Finset.sum_eq_zero fun i _ => hi _ ?_
  linarith only [hn',hx,norm_center i,norm_sub_norm_le x (center i)]

theorem outer (ho : ∀ x, ‖x‖ ≤ 88*n → b x = 0)
    (x : Point 2) (hx : ‖x‖ ≤ 8*(10*n)) : pile n b x = 0 := by
  rw [pile_apply]
  exact Finset.sum_eq_zero fun i _ => ho _ ((norm_sub_le _ _).trans
    (by linarith only [hx,norm_center i]))

theorem below {a : RealTest} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (ha : Window a) (hs : ∀ x, ‖x‖ ≤ 18*n → c ≤ a x)
    (hl : ∀ x, f x ≤ 1) (hi : ∀ x, 2 < ‖x‖ → f x = 0)
    (i : Label n) (x : Point 2) :
    (c • pile n f) x ≤ shifted (center i) a x := by
  change c * pile n f x ≤ a (x-center i)
  by_cases hx : 10*n < ‖x‖
  · rw [inside hn hi x hx,mul_zero]
    exact ha.2 _
  exact (mul_le_of_le_one_right hc (pile_upper n hl hi x)).trans
    (hs _ ((norm_sub_le x _).trans (by linarith only [hx,norm_center i])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Packing
end
