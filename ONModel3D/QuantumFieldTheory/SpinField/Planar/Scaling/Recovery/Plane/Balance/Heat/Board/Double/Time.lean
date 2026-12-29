module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Relabel

/-! Time reflection on an angular double with active labels grouped
into any common basis on the two reflected arcs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open Pressure Real
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] (d : Double X) (n : ℕ)

theorem modes (L t m : ℕ+) (g : ℕ) (ht : t.val = 2*L.val + 2*g)
    {C r s ε : ℝ} (hs : 0 < s) (hm : (m.val : ℝ) ≤ g*s)
    (hb : log (Thermal.Matrix.Z n (2*L) (d.step 0) (d.step 1)) -
        (2*L:ℕ+).val * log ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ≤ 2*(C*r))
    (hu : log (Thermal.Matrix.Z n m (d.step 0) (d.step 1)) -
        m.val * log ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ≤ ε*r/2)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ (Fin L.val → d.Ports n 1)) :
    Heat.Modes ((Thermal.Matrix.Z n t (d.step 0) (d.step 1))⁻¹ •
      (Time.active (d.layer n) L.val g).submatrix (e.prodCongr e) (e.prodCongr e)) C r s ε := by
  obtain ⟨hp,he,_⟩ := d.transfer_data n
  exact (Time.modes (d.layer n) L.val g hp he.le (Thermal.Matrix.transfer_norm_pos n _ _)
    (Thermal.Matrix.Z_pos n t _ _) hs hm (d.time_bound n L t g ht hb)
      (d.time_moment n m hu)).relabel e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
