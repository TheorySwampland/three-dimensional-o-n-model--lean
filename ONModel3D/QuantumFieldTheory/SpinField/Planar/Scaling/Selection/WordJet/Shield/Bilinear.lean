module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Conditional
import Mathlib.Tactic.Ring

/-! Exact identities for the two-copy test. Project each copy with
the records retained in that copy only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine
open scoped Classical

variable {Ω Y Z : Type} {s : Finset Ω} {q : Ω → ℝ} {b : Ω → Y} {v : Ω → Z}

def average (s : Finset Ω) (q : Ω → ℝ) (f : Ω → Direction) : Direction :=
  ∑ x ∈ s, C (q x) * f x

def joint (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (F : Ω → Ω → Direction) : Direction :=
  ∑ x ∈ s, ∑ y ∈ s, C (twin s q b x y) * F x y

theorem average_project (hq : ∀ x ∈ s, 0 ≤ q x) (f G : Ω → Direction)
    (hG : ∀ x y, b x = b y → G x = G y) :
    average s q (fun x => G x * f x) =
      average s q (fun x => G x * project s q b f x) := by
  have hm (x) (hx : x ∈ s) := mem_image_of_mem b hx
  unfold average
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm
    (fun x => C (q x) * (G x * project s q b f x))]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have he (u : Ω → Direction) :
      (∑ x ∈ s with b x = b z, C (q x) * (G x * u x)) =
        G z * ∑ x ∈ s with b x = b z, C (q x) * u x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hG x z (mem_filter.mp hx).2, mul_left_comm]
  rw [he, he]
  refine congrArg (G z * ·) ?_
  refine (mean_identity (s := s.filter fun x => b x = b z)
    (fun x hx => hq x (mem_filter.mp hx).1) f).trans ?_
  exact sum_congr rfl fun x hx => by rw [project, (mem_filter.mp hx).2]

theorem joint_sub (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (F G : Ω → Ω → Direction) :
    joint s q b (fun x y => F x y - G x y) = joint s q b F - joint s q b G := by
  simp only [joint, mul_sub, sum_sub_distrib]

theorem joint_comm (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (F : Ω → Ω → Direction) :
    joint s q b F = joint s q b (fun x y => F y x) := by
  unfold joint
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [twin_comm]

theorem joint_fst (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (f : Ω → Direction) :
    joint s q b (fun x _ => f x) = average s q f := by
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, ← map_sum, twin_row hq b hx]

theorem joint_project (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (G f : Ω → Direction) :
    joint s q b (fun x y => G x * f y) = average s q (fun x => G x * project s q b f x) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [project_eq, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [twin, map_mul]; ring

/-- The test may depend on the second point, but depends on the
first point only through the base and its outside record. -/
theorem joint_pull (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (v : Ω → Z)
    (f : Ω → Direction) (G : Ω → Ω → Direction)
    (hG : ∀ x x' y, b x = b x' → v x = v x' → G x y = G x' y) :
    joint s q b (fun x y => G x y * f x) =
    joint s q b (fun x y => G x y * project s q (fun z => (b z, v z)) f x) := by
  unfold joint
  rw [sum_comm, sum_comm (f := fun x y =>
    C (twin s q b x y) * (G x y * project s q (fun z => (b z, v z)) f x))]
  refine sum_congr rfl fun y _ => ?_
  have ht (u : Ω → Direction) :
      (∑ x ∈ s, C (twin s q b x y) * (G x y * u x)) =
        average s q (fun x => (C (kernel s q b x y) * G x y) * u x) := by
    exact sum_congr rfl fun _ _ => by rw [twin, map_mul]; ring
  rw [ht, ht]
  refine average_project hq _ _ ?_
  intro x x' he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  simp only [hG x x' y h₁ h₂, kernel, mass, h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
