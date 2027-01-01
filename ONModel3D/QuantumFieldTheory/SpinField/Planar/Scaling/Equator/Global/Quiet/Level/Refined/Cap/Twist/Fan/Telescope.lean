module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Index
import Mathlib.Tactic.Ring

/-! Compute each node of the hyperbolic tree using an actual prefix
and two successive windows. In a common window the intermediate
prefix cancels, including any part of the previous arc already seen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Finset

variable {α : Type*} {k n j N : ℕ} {x : ℂ}

def increment (k : ℕ) (D : ℝ → Set α) (f : Set α → ℂ)
    (W : ℕ → ℕ → Set α) (n j : ℕ) :=
  f (W n j ∩ D (angle k n (j+1))) - f (W n j ∩ D (angle k n j))

theorem start (hk : 0 < k) (D : ℝ → Set α) (f : Set α → ℂ) (W : ℕ → ℕ → Set α) :
    ∑ j ∈ range (count k 0), increment k D f (parent W) 0 j = f (D (2*π)) - f (D 0) := by
  have h := sum_range_sub (fun j => f (D (angle k 0 j))) (count k 0)
  rw [last hk,first] at h
  simpa only [increment,parent,univ_inter] using h

theorem split (k n j : ℕ) (D : ℝ → Set α) (f : Set α → ℂ) (W : ℕ → ℕ → Set α) :
    increment k D f W n j =
      increment k D f (parent W) (n+1) (2*j) + increment k D f (parent W) (n+1) (2*j+1) := by
  simp only [increment,even,odd,double,both]
  ring

def partition (hk : 0 < k) (N : ℕ) (D : ℝ → Set α) (f : Set α → ℂ) (W : ℕ → ℕ → Set α)
    (he : f (D (2*π)) - f (D 0) = x) : Tree k N x where
  incoming := increment k D f (parent W)
  clipped := increment k D f W
  start := (start hk D f W).trans he
  split := fun n _ j _ => split k n j D f W

def difference (f : Set α → ℂ) (E F U V : Set α) :=
  f (U ∩ F) + f (V ∩ E) - f (U ∩ E) - f (V ∩ F)

theorem charge (hk : 0 < k) (N : ℕ) (D : ℝ → Set α) (f : Set α → ℂ)
    (W : ℕ → ℕ → Set α) (he : f (D (2*π)) - f (D 0) = x) (n j : ℕ) :
    (partition hk N D f W he).charge n j = difference f
      (D (angle k n j)) (D (angle k n (j+1))) (W n j) (parent W n j) := by
  simp only [Tree.charge,partition,increment,difference]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
