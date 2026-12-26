module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

/-! Conditions on a fixed macroscopic collection of sampling windows.
Distinct atoms are allowed. Repeated occurrences of an atom need not
satisfy the separation requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)

def near (n : ℕ) (δ : ℝ) (w v : Dose) : ℝ :=
  sum w fun i => sum v fun j => if δ ≤ dist (point n i) (point n j) then 0 else 1

def Supported (n : ℕ) (P : List Dose) (A : Set (Point 2)) :=
  ∀ w ∈ P, ∀ i ∈ w.support, point n i ∈ A

def Spots (P : List (Point 2)) (A : Set (Point 2)) := ∀ x ∈ P, x ∈ A

variable {α : Type*}

def Scattered (L : Filter α) (n : α → ℕ) (P : α → List Dose) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ a in L, (P a).Pairwise (fun w v => near (n a) δ w v ≤ ε)

structure Local (L : Filter α) (n : α → ℕ) (P : α → List Dose)
    (k : ℕ) (A : Set (Point 2)) : Prop where
  length : ∀ᶠ a in L, (P a).length = k
  prob : ∀ᶠ a in L, Probability (P a)
  supported : ∀ᶠ a in L, Supported (n a) (P a) A
  scattered : Scattered L n P

def Apart (ρ : ℝ) (A B : Set (Point 2)) :=
  ∀ x ∈ A, ∀ y ∈ B, ρ ≤ dist x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
