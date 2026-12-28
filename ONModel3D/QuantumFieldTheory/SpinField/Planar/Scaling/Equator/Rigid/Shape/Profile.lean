module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Trace
import UniqueCFT.Analysis.Multiplicative

/-! A common shape of the separated moments, even restricted to
clusters with visible unit pair, forces the radial profile to be a
multiplicative character. No inversion or field scaling enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision NonGaussian QFTInfra.Foundation
open Harmonic.Pair (axisPoint axis_ne)
open Sparse (Agree)
open Orbit (gain gain_pos timeAct timeAct_mem)
open Selection.Speed (spacing)
open scoped Topology

def Shape (ν : State) (S : LatticeFamily) (p : RealTest) : Prop :=
  ∀ P ∈ clusterLaws ν S p, 0 < line P 1 →
    ∀ Q ∈ clusterLaws ν S p, 0 < line Q 1 →
      ∀ n, Agree (normalizedKernel P) (normalizedKernel Q) n

namespace Shape

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    (h : Shape ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p)
    (hu : 0 < line P 1)

include h hP hu in
theorem ratio (hQ : Q ∈ clusterLaws ν S p) (hv : 0 < line Q 1) (r : ℝ) (hr : 0 < r) :
    line P r / line P 1 = line Q r / line Q 1 := by
  have he := h P hP hu Q hQ hv 2 ![0,0] ![axisPoint r, 0]
    (Matrix.injective_pair_iff_ne.mpr (axis_ne hr))
  change (Real.sqrt (line P 1))⁻¹ ^ 2 * line P r =
    (Real.sqrt (line Q 1))⁻¹ ^ 2 * line Q r at he
  rwa [inv_pow, inv_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, ← div_eq_inv_mul,
    ← div_eq_inv_mul] at he

include hν hS hp hP hu

theorem moved (s : ℝ) : 0 < line (timeAct p s P) 1 := by
  have ht := Visible.positive hν hS hp hP hu _ (Real.exp_pos s)
  have he := line_timeAct hν hS hp hP s one_pos
  rw [mul_one] at he
  exact pos_of_mul_pos_right (ht.trans_eq he) (sq_nonneg _)

include h

theorem profile :
    ∃ d : ℝ, ∀ x : ℝ, 0 < x → line P x / line P 1 = x ^ (-2*d) := by
  let f := fun t => line P (Real.exp t) / line P 1
  have hc : Continuous f :=
    ((continuous_line hν hS hp hP).comp_continuous Real.continuous_exp
      (fun t => Real.exp_pos t)).div_const _
  have hf (s t : ℝ) : f (s+t) = f s * f t := by
    have he := h.ratio hP hu (timeAct_mem hν hS hp hP s)
      (moved hν hS hp hP hu s) _ (Real.exp_pos t)
    have hm := line_timeAct hν hS hp hP s one_pos
    rw [mul_one] at hm
    unfold f
    rw [Real.exp_add, line_timeAct hν hS hp hP s (Real.exp_pos t), he, hm]
    have hp' := moved hν hS hp hP hu s
    field_simp
  obtain ⟨c, he⟩ := UniqueCFT.exists_exp_of_measurable_mul f hc.measurable
    (fun t => div_pos (Visible.positive hν hS hp hP hu _ (Real.exp_pos t)) hu) hf
  refine ⟨-c/2, fun x hx => ?_⟩
  have hr := he (Real.log x)
  unfold f at hr
  rw [Real.exp_log hx] at hr
  rw [show -2 * (-c/2) = c by ring, Real.rpow_def_of_pos hx]
  exact hr

end Shape
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
