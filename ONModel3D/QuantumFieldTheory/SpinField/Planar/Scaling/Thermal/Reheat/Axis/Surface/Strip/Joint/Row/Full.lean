module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Restore
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Full
import Mathlib.Tactic.Ring

/-! Factor the layer with every horizontal seam open into two pairs of thermal columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Strip.Board.Layer (legs gram)
open Planar.Recovery.Plane.Balance.Joint.Column (pairLayer)

private theorem legs_flatten (n : ℕ) (m y : ℕ+) (a b : Spins n m y) :
    Strip.Board.Layer.legs β n (flatten n m y a) (flatten n m y b) =
      Strip.Board.Layer.legs β n a.1 b.1 * Strip.Board.Layer.legs β n a.2 b.2 := by
  unfold Strip.Board.Layer.legs
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

private theorem legs_rim (n : ℕ) (m y : ℕ+) (x : Spins n m y) (p : Faces n y) :
    Strip.Board.Layer.legs β n (flatten n m y x ∘ pin m y) (rim n y p) =
      Strip.Board.Layer.legs β n (x.1 ∘ Column.Layer.bind m y) p.1 *
        Strip.Board.Layer.legs β n (x.2 ∘ Column.Layer.bind m y) p.2 := by
  unfold Strip.Board.Layer.legs
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

theorem pair_layer (n : ℕ) (m y : ℕ+) {X Y : Type}
    (e : X × Y ≃ Faces n y) (r : X × Y) (i j : Spins n m y) :
    Column.pairLayer (Strip.Column.Layer.layer β n m y) e r i j =
      ∑ x : Spins n m y, cost β n m y x *
        Strip.Board.Layer.legs β n (flatten n m y x ∘ pin m y) (rim n y (e r)) *
        Strip.Board.Layer.legs β n (flatten n m y x) (flatten n m y i) *
        Strip.Board.Layer.legs β n (flatten n m y x) (flatten n m y j) := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  rw [Fintype.sum_prod_type]
  simp only [Column.pairLayer, kronecker_apply, Strip.Column.Layer.layer, Planar.Recovery.Plane.Balance.Heat.Board.Layer.layer,
    Matrix.of_apply, cost, legs_rim, legs_flatten]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {K Z : Type} [Fintype K] [Fintype Z]

def opened (n : ℕ) (f : Fin 2 → Z → Z) (L R : K → Z)
    (p : (K → Angular.Bits n) × (K → Angular.Bits n)) :
    Matrix (Z → Angular.Bits n) (Z → Angular.Bits n) ℝ :=
  Matrix.of fun i j => ∑ x : Z → Angular.Bits n,
    ((Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) x)^2) /
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ L) (x ∘ R) *
      (Strip.Board.Layer.legs β n (x ∘ L) p.1 * Strip.Board.Layer.legs β n (x ∘ R) p.2) *
      Strip.Board.Layer.legs β n x i * Strip.Board.Layer.legs β n x j

variable (n : ℕ) (d a y : ℕ+)

theorem pack_legs (x i : World d a y → Angular.Bits n) :
    legs β n x i =
      legs β n (x ∘ left d a y) (i ∘ left d a y) *
      legs β n (x ∘ right d a y) (i ∘ right d a y) := by
  unfold legs
  rw [← (layout d a y).prod_comp (fun p => gram β n (x p) (i p)),Fintype.prod_sum_type]
  simp only [layout_left,layout_right,Function.comp_apply]

theorem east_legs (x : World d a y → Angular.Bits n) (v : Rim y → Angular.Bits n) :
    legs β n (x ∘ right d a y ∘ pin a y ∘ mate y) v =
    legs β n (x ∘ right d a y ∘ pin a y) (rim n y (eastRim n y v)) := by
  unfold legs
  refine Fintype.prod_equiv (mate y) _ _ fun r => ?_
  simp only [eastRim,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.arrowCongr_apply,
    Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]

private theorem cancel (F : Fintype (World d a y → Angular.Bits n))
    (x : World d a y → Angular.Bits n) :
    ((@Fintype.card _ F : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) (fun p => p + ![(1,0),(0,1)] (0 : Fin 2))
        (fun p => p + ![(1,0),(0,1)] (1 : Fin 2)) x)^2) /
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ left d a y ∘ pin d y)
        (x ∘ right d a y ∘ pin a y ∘ mate y) =
      cost β n d y (west n d a y x) * cost β n a y (east n d a y x) := by
  have hp : 0 < Kernel.vertical (β : ℝ) (Angular.canonical n)
      (x ∘ left d a y ∘ pin d y) (x ∘ right d a y ∘ pin a y ∘ mate y) :=
    Finset.prod_pos fun _ _ => Real.exp_pos _
  refine (div_eq_iff hp.ne').mpr (Eq.trans ?_ (restored β n d a y x))
  unfold Strip.Board.Space.flatWeight
  refine congrArg₂ (· * ·) ?_ rfl
  exact congrArg (fun G : Fintype (World d a y → Angular.Bits n) =>
    (@Fintype.card _ G : ℝ)⁻¹) (Subsingleton.elim F _)

set_option maxHeartbeats 700000 in
theorem full {O K : Type} (e : O × K ≃ (Rim y → Angular.Bits n)) (u v : O × K) :
    opened β n (fun j p => p + ![(1,0),(0,1)] j)
      (left d a y ∘ pin d y) (right d a y ∘ pin a y ∘ mate y) (e u,e v) =
      (pairLayer (Strip.Column.Layer.layer β n d y) (e.trans (rim n y).symm) u ⊗ₖ
        pairLayer (Strip.Column.Layer.layer β n a y) (e.trans (eastRim n y)) v).submatrix
          (pack n d a y) (pack n d a y) := by
  ext i j
  rw [submatrix_apply,kroneckerMap_apply,pair_layer,pair_layer,
    paired_sum (pack n d a y),opened,Matrix.of_apply]
  refine Finset.sum_congr (by ext; simp only [Finset.mem_univ]) fun x _ => ?_
  simp only [pack_west,pack_east,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [pack_legs β n d a y x i,pack_legs β n d a y x j,east_legs β n d a y x (e v)]
  rw [cancel β n d a y _ x]
  simp only [west,east,Equiv.apply_symm_apply,Function.comp_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
