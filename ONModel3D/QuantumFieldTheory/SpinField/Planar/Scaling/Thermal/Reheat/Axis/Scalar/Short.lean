module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Primary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Projection
import Mathlib.Tactic.Linarith

/-! The mirror gain makes the dimension-three tensor entries primary.
Their spatial covariance then forces the contracted descendant to vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open QFTInfra.CFT Stress Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Gain Internal)
open Stress.Visible.Spin (Family)
open Equator.Rigid.Special
open Equator.Rigid.Special.Parity (rotate)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q r : ℝ}

theorem short (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hg : Gain (spin G) Δ q) (hq : 2 < q) (v : Family (Space G Δ))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j) = rotate B v i j)
    (hi : ∀ i j, Internal (v i j)) (he : ∀ i j, Eigen G Δ 3 (v i j))
    (ha : Regular r) (j : Fin 3) : (∑ i, raised G Δ ha.radius i (v i j)) = 0 := by
  have hB : (-(1:Tensor)).transpose * (-1) = 1 := by simp
  have hp (i j : Fin 3) : v i j ∈ Primary G Δ 3 := by
    have hn := (hr (-1) hB i j).trans (Parity.rotate_neg v i j)
    exact primary_mem.mpr ⟨he i j, hg.lowest hc hb (he i j).band (by linarith only [hq])
      (hi i j) (Parity.negative (v i j) hn hB hc)⟩
  let z : Family (Primary G Δ 3) := fun i j => ⟨v i j, hp i j⟩
  have hcov := Parity.covariant hc hb z (fun i j => Subtype.ext (hs i j))
    (by apply Subtype.ext; simpa only [Submodule.coe_sum, Submodule.coe_zero] using ht) hr
  rw [Fin.sum_univ_three]
  exact displacement_zero hc hb hcov ha j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
