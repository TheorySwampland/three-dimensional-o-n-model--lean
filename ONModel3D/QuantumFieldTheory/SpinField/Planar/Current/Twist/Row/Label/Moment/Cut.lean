module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut
import Mathlib.Tactic.Ring

/-! Choose two distinct occurrences in a list of physical labels.
The positions are allowed to coincide. The same ordered choice is
used before and after deleting a departure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge Arm Orientation Switch
open Dipole.Label (cut cut_nil cut_cons cut_bound cut_congr)
open StatisticalMechanics.PhaseDiagram XY

variable {I E A : Type} {L : List A} {F H : A → List A → ℝ}

theorem cut_mono (h : ∀ a P, L.Perm (a::P) → F a P ≤ H a P) : cut L F ≤ cut L H := by
  induction L generalizing F H with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [cut_cons, cut_cons]
    exact add_le_add (h a L (.refl _)) (ih fun b P hp =>
      h b (a::P) ((hp.cons a).trans (.swap _ _ _)))

theorem cut_mul (L : List A) (c : ℝ) (F : A → List A → ℝ) :
    c * cut L F = cut L (fun a P => c * F a P) := by
  induction L generalizing F with
  | nil => rw [cut_nil, cut_nil, mul_zero]
  | cons a L ih => rw [cut_cons, mul_add, cut_cons, ih]

theorem cut_nonneg (h : ∀ a P, 0 ≤ F a P) : 0 ≤ cut L F := by
  induction L generalizing F with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg (h _ _) (ih fun _ _ => h _ _)

theorem cut_at {a : A} (ha : a ∈ L) (h : ∀ i P, 0 ≤ F i P) :
    ∃ P, L.Perm (a::P) ∧ F a P ≤ cut L F := by
  induction L generalizing F with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨L, .refl _, le_add_of_nonneg_right (cut_nonneg fun _ _ => h _ _)⟩
    obtain ⟨P,hp,he⟩ := ih ha (F := fun i P => F i (b::P)) (fun _ _ => h _ _)
    exact ⟨b::P,(hp.cons b).trans (.swap _ _ _),he.trans (le_add_of_nonneg_left (h _ _))⟩

theorem depart_cut [DecidableEq I] (a : I) (l : List (I × I)) (L : List A)
    (F : A → List A → I → List (I × I) → ℝ) :
    depart a l (fun x w => cut L (fun b R => F b R x w)) =
      cut L (fun b R => depart a l (F b R)) := by
  induction L generalizing F with
  | nil => simp only [cut_nil, depart_zero]
  | cons b L ih =>
    simp only [cut_cons]
    rw [depart_plus, ih (fun i R => F i (b::R))]

theorem mass_cut [Fintype I] [Fintype E] {g : Graph I E} {J : E → ℝ}
    (L : List A) {F : A → List A → List (I × I) → ℝ} {z : A → List A → ℝ}
    (h : ∀ b R, Mass g J (F b R) (z b R)) :
    Mass g J (fun l => cut L (fun b R => F b R l)) (cut L z) := by
  induction L generalizing F z with
  | nil => exact Mass.zero _ _
  | cons b L ih =>
    exact (h b L).add (ih (F := fun i R => F i (b::R)) (z := fun i R => z i (b::R))
      (fun _ _ => h _ _))

def both (L : List A) (f : A → A → ℝ) :=
  cut L fun i P => legSum P (f i)

theorem both_mul (L : List A) (c : ℝ) (f : A → A → ℝ) :
    c * both L f = both L (fun i j => c * f i j) := by
  simp only [both, cut_mul, legSum_mul]

theorem both_mono {f g : A → A → ℝ} (h : ∀ i ∈ L, ∀ j ∈ L, f i j ≤ g i j) :
    both L f ≤ both L g := by
  refine cut_mono fun i P hi => legSum_mono fun j hj => ?_
  exact h i (hi.mem_iff.mpr List.mem_cons_self) j (hi.mem_iff.mpr (List.mem_cons_of_mem _ hj))

theorem both_bound {f : A → A → ℝ} {C : ℝ}
    (h : ∀ i j R, L.Perm (i::j::R) → f i j ≤ C) :
    both L f ≤ L.length * (((L.length-1:ℕ):ℝ) * C) := by
  refine cut_bound fun i P hi => ?_
  have ht : L.length-1 = P.length := by rw [hi.length_eq, List.length_cons, Nat.add_sub_cancel]
  rw [ht,Dipole.Label.leg_cut]
  exact cut_bound fun j R hj => h i j R (hi.trans (hj.cons _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
