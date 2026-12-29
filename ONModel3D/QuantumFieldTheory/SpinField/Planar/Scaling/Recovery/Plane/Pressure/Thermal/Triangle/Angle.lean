module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Definition

/-! Read the actual time words as open rectangles. The transfer on
the inserted strip is the flat one and the triangular norm is the
canonical angular partition of the folded graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Scaling.Equator.Loop.Time.Light.Slab
open Balance (reflected)
open Balance.Heat.Board.Time (interval)
open Balance.Joint.Column.Layer (Face layer)
open Balance.Joint.Column (panel)
open Balance.Joint (mass)
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

def word (n : ℕ) (q b : ℕ+) : (Fin q.val → Face n b) ≃ Frame.Pair q (Column b n) :=
  ((Equiv.refl _).arrowCongr (face n b)).trans
    (Equiv.arrowProdEquivProdArrow (Fin q.val) (fun _ => Column b n) (fun _ => Column b n))

private theorem actual_interval {C : Type} [Fintype C] [D : DecidableEq C]
    (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (x y : Wire q C) (t u : Wire p C) :
    interval (stripe p V B E) q.val (fun i => (x i,y i)) t u = rect p q V B E x y t u := by
  rw [show D = Classical.typeDecidableEq C from Subsingleton.elim _ _]
  exact interval_rect p q V B E hE x y t u

theorem panel_rect (n : ℕ) (p q b : ℕ+) :
    panel (interval (layer n p b) q.val) =
      Matrix.of fun i j =>
        rect p q (verticalWeight b n) (link b n) (leg b n)
          (word n q b i).1 (word n q b i).2 (wire n p b j.1) (wire n p b j.2) := by
  apply Matrix.ext
  intro i j
  refine (interval_eq (face n b) (wire n p b) _ _ (stripe_eq n p b) q.val i j.1 j.2).trans ?_
  exact actual_interval p q (verticalWeight b n) (link b n) (leg b n) (leg_sum b n) (word n q b i).1 (word n q b i).2
    (wire n p b j.1) (wire n p b j.2)

theorem stripe_norm (n : ℕ) (m b : ℕ+) :
    ‖reflected (stripe m (verticalWeight b n) (link b n) (leg b n))‖ =
      ‖Flat.layer n (2*m) b‖ :=
  (reflected_norm_eq (face n b) (wire n m b) _ _ (stripe_eq n m b)).symm.trans
    (column_norm n m b)

theorem vertical_nonneg (b : ℕ+) (n : ℕ) (q : Column b n) : 0 ≤ verticalWeight b n q :=
  (Finset.prod_pos (fun _ _ => Real.exp_pos _)).le

theorem panel_width (n : ℕ) (m p b : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k) :
    mass (panel (interval (layer n p b) (m+m).val)) ≤
      ‖Flat.layer n (2*m) b‖^k * ((graph m b).canonicalPartition n Finset.univ)^2 := by
  rw [panel_rect,← stripe_norm n m b,canonicalPartition_eq_board]
  exact Frame.width m (verticalWeight b n) (link b n) (leg b n) (vertical_nonneg b n) (leg_sum b n) p k hp (word n (m+m) b)
    ((wire n p b).prodCongr (wire n p b))

theorem panel_height (n : ℕ) (m p b : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k) :
    mass (panel (interval (layer n (m+m) b) p.val)) ≤
      ‖Flat.layer n (2*m) b‖^k * ((graph m b).canonicalPartition n Finset.univ)^2 := by
  rw [panel_rect,← stripe_norm n m b,canonicalPartition_eq_board]
  exact Frame.height m (verticalWeight b n) (link b n) (leg b n)
    (vertical_nonneg b n) (leg_sum b n) p k hp (word n p b)
    ((wire n (m+m) b).prodCongr (wire n (m+m) b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
