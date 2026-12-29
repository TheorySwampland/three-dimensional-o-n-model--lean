module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Joined.Definition
import Mathlib.Tactic.Ring

/-! The layer with every horizontal seam exposed is exactly the product of four open columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open NonGaussian (betaChi)
open Balance.Heat.Board.Layer (legs)
open Balance.Joint.Column (pairLayer)
open Balance.Joint.Column.Layer (layer)

variable (n : ℕ) (d a y : ℕ+)

private theorem cancel (F : Fintype (World d a y → Angular.Bits n))
    (x : World d a y → Angular.Bits n) :
    ((@Fintype.card _ F : ℝ)⁻¹ *
      (Kernel.half betaChi (Angular.canonical n) (fun p => p + ![(1,0),(0,1)] (0 : Fin 2))
        (fun p => p + ![(1,0),(0,1)] (1 : Fin 2)) x)^2) /
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
        (x ∘ right d a y ∘ pin a y ∘ mate y) =
      cost n d y (west n d a y x) * cost n a y (east n d a y x) := by
  have hp : 0 < Kernel.vertical betaChi (Angular.canonical n)
      (x ∘ left d a y ∘ pin d y) (x ∘ right d a y ∘ pin a y ∘ mate y) :=
    Finset.prod_pos fun _ _ => Real.exp_pos _
  refine (div_eq_iff hp.ne').mpr (Eq.trans ?_ (restored n d a y x))
  unfold Balance.Heat.Board.Space.flatWeight
  refine congrArg₂ (· * ·) ?_ rfl
  exact congrArg (fun G : Fintype (World d a y → Angular.Bits n) =>
    (@Fintype.card _ G : ℝ)⁻¹) (Subsingleton.elim F _)

private theorem paired_sum {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (e : X ≃ I × J) (f : I → ℝ) (g : J → ℝ) :
    (∑ i, f i)*(∑ j, g j) = ∑ x, f (e x).1 * g (e x).2 := by
  rw [e.sum_comp (fun p => f p.1 * g p.2)]
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]

set_option maxHeartbeats 700000 in
theorem full {O K : Type} (e : O × K ≃ (Rim y → Angular.Bits n)) (u v : O × K) :
    opened n (fun j p => p + ![(1,0),(0,1)] j)
      (left d a y ∘ pin d y) (right d a y ∘ pin a y ∘ mate y) (e u,e v) =
      (pairLayer (layer n d y) (e.trans (rim n y).symm) u ⊗ₖ
        pairLayer (layer n a y) (e.trans (eastRim n y)) v).submatrix
          (pack n d a y) (pack n d a y) := by
  ext i j
  rw [submatrix_apply,kroneckerMap_apply,pair_layer,pair_layer,
    paired_sum (pack n d a y),opened,Matrix.of_apply]
  refine Finset.sum_congr (by ext; simp only [Finset.mem_univ]) fun x _ => ?_
  simp only [pack_west,pack_east,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [pack_legs n d a y x i,pack_legs n d a y x j,east_legs n d a y x (e v)]
  rw [cancel n d a y _ x]
  simp only [west,east,Equiv.apply_symm_apply,Function.comp_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
