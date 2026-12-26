module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A pair of positive tests at one center. The tests share an outer
support box but their regions of strict positivity need not overlap.
All lattice coefficients include the cell volume and omit the field unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def step (j : ℕ) := Harmonic.Magnetic.mesh (j+3)

theorem step_eq (j : ℕ) : (step j).val = (8 * (2:ℝ)^j)⁻¹ := by
  change ((2:ℝ)^(j+3))⁻¹ = _
  rw [pow_add, mul_comm]
  norm_num

def weight (a : Spacing) (f : RealTest) (x : Site) := a.val^3 * f (latticePoint a.val x)

def Width (D : ℝ) (m : ℕ) (u : Spacing) : Prop :=
  D ≤ (2:ℝ)^m * u.val ∧ (2:ℝ)^m * u.val ≤ 2*D

structure Shape (D : ℝ) (f : Fin 2 → RealTest) : Prop where
  nonneg : ∀ l x, 0 ≤ f l x
  upper : ∀ l x, f l x ≤ D
  support : ∀ l x, f l x ≠ 0 → ‖x‖ ≤ D
  peak : ∀ l, ∃ p : Point 2, ‖p‖ ≤ D ∧ ∀ x, ‖x-p‖ ≤ 1/D → 1/D ≤ f l x

def patch (i b : ℕ) (o : Site) := (box (2^(i+b))).image (fun x => x+o)
def core (i : ℕ) (o : Site) := (Box.region i).image (fun x => x+o)

def Located (j : ℕ) (X : Point 2) (o : Site) : Prop :=
  ‖latticePoint (step j).val o - X‖ ≤ 1/32

abbrev Weights := Fin 2 → Site → ℝ

def weights (j : ℕ) (f : Fin 2 → RealTest) : Weights := fun l => weight (step j) (f l)

structure Packet (i b : ℕ) (o : Site) (c C : ℝ) (f : Weights) : Prop where
  nonneg : ∀ l x, 0 ≤ f l x
  support : ∀ l x, x ∉ patch i b o → f l x = 0
  inside : core i o ⊆ patch i b o
  lower : ∀ x ∈ core i o, c / Box.vol i ≤ f 0 x
  second : c ≤ ∑ x ∈ patch i b o, f 1 x
  upper : ∀ l, ∑ x ∈ patch i b o, f l x ≤ C

def reading (ν : State) (P Q : Finset Site) (f g : Weights) : ℝ :=
  ∑ x ∈ Q, ∑ t ∈ Q, ∑ u ∈ P, ∑ v ∈ P,
    g 0 x * g 1 t * f 0 u * f 1 v * U ν x t u v

def Widths (D : ℝ) (m n : ℕ) (u v : Spacing) := Width D m u ∧ Width D n v

def Cross (j : ℕ) (P Q : Finset Site) : Prop :=
  ∀ x ∈ Q, ∀ u ∈ P, Band j x u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
end
