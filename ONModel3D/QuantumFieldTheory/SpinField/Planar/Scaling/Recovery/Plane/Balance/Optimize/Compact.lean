module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
import Mathlib.Tactic.Linarith

/-! Existence of a constrained minimum and the radial price
comparison there. Neither input is required to be invertible. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Filter Set
open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}
variable {P Q : Matrix (G I) (G I) ℝ} {p q : Matrix I I ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (ht : P.trace = 1) (hu : Q.trace = 1)

include hP hQ ht hu

theorem exists_minimum (hL : 0 ≤ L) :
    ∃ h ∈ box I L, IsMinOn (objective P Q) (box I L) h := by
  have ha : ContinuousOn (fun h => Real.log (price P h)) (box I L) :=
    (price_continuous P).continuousOn.log fun _ hh => (price_pos hP ht (positive hh)).ne'
  have hb : ContinuousOn (fun h => Real.log (price Q h⁻¹)) (box I L) :=
    ((price_continuous Q).comp_continuousOn (continuousOn_inv I L)).log
      fun _ hh => (price_pos hQ hu (positive (inverse hh))).ne'
  exact (compact I L).exists_isMinOn ⟨1,one_mem I hL⟩ (ha.add hb)

theorem objective_eq (hh : h ∈ box I L) :
    objective P Q h = Real.log (price P h * price Q h⁻¹) :=
  (Real.log_mul (price_pos hP ht (positive hh)).ne'
    (price_pos hQ hu (positive (inverse hh))).ne').symm

theorem objective_le (hh : h ∈ box I L)
    (hp : Shared (tilt P h) p) (hq : Shared (tilt Q h⁻¹) q) (d : Resolution h)
    (hd : ∀ i, 0 < d.val i) :
    objective P Q h ≤ 16 * ((p-q) * logarithm d).trace := by
  have ha := hp.log_lower hP ht (positive hh).posSemidef.nonneg d hd
  have hb := hq.log_lower hQ hu (positive (inverse hh)).posSemidef.nonneg
    (reciprocal d hd) (fun i => inv_pos.mpr (hd i))
  rw [log_reciprocal,Matrix.mul_neg,trace_neg] at hb
  rw [objective,Matrix.sub_mul,trace_sub]
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
