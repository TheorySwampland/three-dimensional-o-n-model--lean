module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Descent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Compare a constrained minimizer with the feasible logarithmic
descent toward a trace-norm witness. The one-sided derivative gives
the required inequality even on a multiple boundary eigenspace. -/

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

theorem derivative (hh : h ∈ box I L)
    (hp : Shared (tilt P h) p) (hq : Shared (tilt Q h⁻¹) q) (x : Matrix I I ℝ) :
    HasDerivAt (fun t : ℝ => objective P Q (h+t • (CFC.sqrt h * x * CFC.sqrt h)))
      (16 * ((p-q) * x).trace) 0 := by
  let v := CFC.sqrt h * x * CFC.sqrt h
  let g (t : ℝ) := h+t • v
  have he : g 0 = h := by simp only [g,zero_smul,add_zero]
  have hf : HasDerivAt g v 0 := by
    simpa only [g,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add h
  have h₁ := hp.deriv (x := x) hP ht (positive hh) he hf
  have h₂ := hq.deriv hQ hu (positive (inverse hh)) (f := fun t => (g t)⁻¹)
    (by rw [he]) (inverse_deriv (x := x) (positive hh))
  refine (h₁.add h₂).congr_deriv ?_
  rw [Matrix.mul_neg,trace_neg,Matrix.sub_mul,trace_sub]
  ring

theorem variation (hh : h ∈ box I L) (hm : IsMinOn (objective P Q) (box I L) h)
    (hp : Shared (tilt P h) p) (hq : Shared (tilt Q h⁻¹) q)
    (d : Resolution h) (hl : (-L) • (1 : Matrix I I ℝ) ≤ x) (hr : x ≤ L • 1) :
    0 ≤ 16 * ((p-q) * (x-logarithm d)).trace := by
  have hf := derivative hP hQ ht hu hh hp hq (x-logarithm d)
  refine ge_of_tendsto hf.tendsto_slope_zero_right ?_
  filter_upwards [feasible hh d hl hr,self_mem_nhdsWithin] with t ht ht'
  rw [zero_add,zero_smul,add_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr (isMinOn_iff.mp hm _ ht))

theorem at_minimum (hh : h ∈ box I L) (hm : IsMinOn (objective P Q) (box I L) h)
    (hL : 0 ≤ L) (hp : p.IsHermitian) (hq : q.IsHermitian)
    (ha : Shared (tilt P h) p) (hb : Shared (tilt Q h⁻¹) q) :
    16 * L * nuclear (p-q) ≤ -Real.log (price P h * price Q h⁻¹) := by
  obtain ⟨B,hl,hr,hx⟩ := witness (hp.sub hq) hL
  let d := Resolution.spectral (positive hh).posSemidef
  have hd : ∀ i, 0 < d.val i := (positive hh).eigenvalues_pos
  have hv := variation hP hQ ht hu hh hm ha hb d hl hr
  have hy := objective_le hP hQ ht hu hh ha hb d hd
  rw [Matrix.mul_sub,trace_sub,hx] at hv
  rw [objective_eq hP hQ ht hu hh] at hy
  linarith only [hv,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
