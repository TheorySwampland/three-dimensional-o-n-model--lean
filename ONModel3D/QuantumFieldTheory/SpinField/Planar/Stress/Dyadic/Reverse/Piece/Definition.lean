module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Cut

/-! Geometry for comparing one additional deletion with an inner free box.
I is the local update region and S is its exterior boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open Critical.Cut (crossing)

structure Window (r k g m : ℕ) (D K : Finset LatticeBond) where
  I : Finset Site
  S : Finset Site
  A : Finset Site
  U : Finset Site
  Z : Finset Site
  z : Site
  boundary : S = neighborhood I \ I
  inside : box r ⊆ box (4 * (k - g))
  outer : ∀ e ∈ D ∪ K, e.1 ∉ box (4 * (k - g)) ∧ target e ∉ box (4 * (k - g))
  cut : ∀ e ∈ crossing (box (4 * (k - g))), e.1 ∈ A ∧ target e ∈ A
  patch : ∀ e ∈ K, e.1 ∈ U ∧ target e ∈ U
  patch_sub : U ⊆ I
  outside : Disjoint (I ∪ S) (box (4 * (k - g)))
  avoids : Disjoint I A
  size : ∀ x ∈ S, ‖x - z‖ ≤ (g : ℝ)
  gap_inner : ∀ x ∈ box r, ∀ y ∈ A, (r : ℝ) / 2 ≤ ‖x - y‖
  gap_outer : ∀ x ∈ S, ∀ y ∈ A, (g : ℝ) ≤ ‖x - y‖
  gap_patch : ∀ x ∈ U, ∀ y ∈ S ∪ A, (g : ℝ) / 32 ≤ ‖x - y‖
  count : Z.card * m ≤ 8 * g
  cover : ∀ x ∈ U, ∃ y ∈ Z, ‖x - y‖ ≤ 10 * (m : ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
