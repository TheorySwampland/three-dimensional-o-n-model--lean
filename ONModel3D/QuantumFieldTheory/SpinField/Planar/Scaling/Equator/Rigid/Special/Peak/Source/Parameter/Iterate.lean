module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Parameter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiating the magnetic gap repeatedly replaces only the
compact bump. The reference value disappears at the first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (smooth_deriv codim bump)
open Equator.Quiet.Profile.Insertion (Frame)
open Peak (Sample)
open Peak.Curvature
open scoped Topology ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable {F : Frame} {a M C η t o q p' B : ℝ} {j m : ℕ}

theorem bump_test (j : ℕ) : Source.Reference.Test (iteratedDeriv j bump) := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; exact Source.Reference.test_bump
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.derivative

theorem moving_smooth (hν : IsFreeBoundaryState betaChi F.ν)
    {k : ℝ → ℝ} (hk : Source.Reference.Test k) (t : ℝ) :
    HasDerivAt (fun y => Equator.Quiet.Profile.smooth F.ν k (F.t+y))
      (Equator.Quiet.Profile.smooth F.ν (deriv k) (F.t+t)) t := by
  have hh := smooth_deriv hν hk.regular hk.compact (F.t+t)
  have h := hh.comp t ((hasDerivAt_id' t).const_add F.t)
  rw [mul_one] at h
  exact h

theorem gap_iterate (hν : IsFreeBoundaryState betaChi F.ν) (a o : ℝ) (j : ℕ) :
    iteratedDeriv (j+1) (gap F a o) =
      fun t => a⁻¹*(Equator.Quiet.Profile.smooth F.ν (deriv (deriv (iteratedDeriv j bump))) (F.t+t)/2) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_one,iteratedDeriv_zero]
    funext t
    have hh := moving_smooth hν Source.Reference.test_bump.derivative t
    exact ((((hh.div_const 2).const_add 3).sub_const (codim F.ν (F.t+o))).const_mul a⁻¹).deriv
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext t
    have hh := moving_smooth hν (bump_test j).derivative.derivative t
    exact ((hh.div_const 2).const_mul a⁻¹).deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter
end
