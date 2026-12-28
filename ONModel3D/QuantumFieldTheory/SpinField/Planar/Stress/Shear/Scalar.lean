module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Identity

/-! The fourth magnetic shear is itself the radial profile of one
polarization. Its renormalized limit is the infimum of the finite-width
squares as soon as arbitrary positive power losses are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ h : ℝ}

private theorem product_packet (hΔ : 0 < Δ) (hh : 0 < h) (h1 : h < 1) :
    product G Δ (packet hh h1) (packetWeight Δ h) (packet hh h1) (packetWeight Δ h) =
    4 * product G Δ (face hh h1) (coefficient Δ (bareUnit Δ) h (polarization .shear))
      (face hh h1) (coefficient Δ (bareUnit Δ) h (polarization .shear)) := by
  have h₀ (s : Bool) := (shear_weight s).1
  have h₁ (s : Bool) := (shear_weight s).2.1
  have h₂ (s : Bool) := (shear_weight s).2.2
  simp only [product, Fintype.sum_prod_type, Fin.sum_univ_three,
    packet, packetWeight, coefficient, amplitude, bare_coefficient hΔ,
    h₀, h₁, h₂, mul_zero, zero_mul, one_mul, zero_add, Finset.sum_const_zero, Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem square_profile (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) :
    shearSquare P Δ h = 2 * profile G Δ (bareUnit Δ)
      (polarization .shear) (polarization .shear) (h ^ 2) := by
  have hp := product_packet (G := G) hΔ hh h1
  rw [packet_square hm, product_face hc, ← sq] at hp
  linarith

theorem geometric_square (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x) :
    GeometricConvex (shearSquare P Δ) := by
  intro x hx hx' y hy hy' z hz he
  have hz' : z < 1 := by nlinarith [mul_lt_mul_of_pos_right hx' hy]
  rw [square_profile hΔ hc hm hx hx', square_profile hΔ hc hm hy hy',
    square_profile hΔ hc hm hz hz']
  have hs := geometric_profile hc (polarization .shear) (bareUnit Δ) x hx hx' y hy hy' z hz he
  dsimp only at hs
  nlinarith

theorem monotone_square (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hb : Subpower (shearSquare P Δ)) :
    MonotoneOn (shearSquare P Δ) (Set.Ioo 0 1) :=
  (geometric_square hΔ hc hm).monotone (fun _ => square_nonneg hc hm) hb

theorem limit_square (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hb : Subpower (shearSquare P Δ)) :
    Tendsto (shearSquare P Δ) (𝓝[>] 0) (𝓝 (sInf (shearSquare P Δ '' Set.Ioo 0 1))) :=
  (geometric_square hΔ hc hm).limit (fun _ => square_nonneg hc hm) hb

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
