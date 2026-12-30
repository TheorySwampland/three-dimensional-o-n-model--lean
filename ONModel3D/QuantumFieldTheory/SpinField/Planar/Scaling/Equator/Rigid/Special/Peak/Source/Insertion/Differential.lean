module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Logarithmic length variations on one actual lattice. Both
the magnetic field strength and the local contact coefficient use
the same smoothed normalization and its derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian
open Equator.Quiet.Profile (gain amp codim bump smooth bump_smooth bump_compact smooth_deriv)

def drift (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) :=
  smooth ν (deriv (deriv bump)) t / 2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}

theorem codim_hasDerivAt (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    HasDerivAt (codim ν) (drift ν t) t :=
  ((smooth_deriv hν (contDiff_infty_iff_deriv.mp bump_smooth).2
    bump_compact.deriv t).div_const 2).const_add 3

theorem gain_in_log (ν : ProbabilityMeasure (SpinConfiguration 2)) (t a : ℝ) :
    gain ν t (exp a) = exp (-(3 * a) + (smooth ν bump t - smooth ν bump (t + a)) / 2) := by
  rw [gain, log_exp, amp, amp, ← exp_sub, exp_add, exp_neg, mul_comm 3, exp_mul]
  congr 2
  · norm_cast
  · ring

theorem gain_hasDerivAt_exp (hν : IsFreeBoundaryState betaChi ν) (t a : ℝ) :
    HasDerivAt (fun r => gain ν t (exp r))
      (-codim ν (t + a) * gain ν t (exp a)) a := by
  have h₁ := (smooth_deriv hν bump_smooth bump_compact (t + a)).comp a
    ((hasDerivAt_id' a).const_add t)
  have h₂ := (((hasDerivAt_id' a).const_mul 3).neg.add
    ((h₁.const_sub (smooth ν bump t)).div_const 2)).exp
  refine (h₂.congr_of_eventuallyEq (Eventually.of_forall fun r => gain_in_log ν t r)).congr_deriv ?_
  rw [gain_in_log, codim]
  dsimp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply]
  ring

theorem source_hasDerivAt (hν : IsFreeBoundaryState betaChi F.ν)
    (W ω b : Point 2 → ℝ) (x : Point 2) :
    HasDerivAt (fun r : ℝ => F.source W (ω + r • b) x)
      (-codim F.ν (F.t + ω x) * b x * F.source W ω x) 0 := by
  have h := gain_hasDerivAt_exp hν F.t (ω x + 0 * b x)
  have hd := (h.comp 0 (((hasDerivAt_id' (0 : ℝ)).mul_const (b x)).const_add
    (ω x))).const_mul (W x)
  refine hd.congr_deriv ?_
  simp only [Frame.source, zero_mul, add_zero]
  ring

theorem correction_hasDerivAt (hν : IsFreeBoundaryState betaChi F.ν)
    (u : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    HasDerivAt (fun r : ℝ => F.correction u z (ω + r • b))
      (drift F.ν (F.t + ω (F.position z)) * b (F.position z)) 0 := by
  have h := codim_hasDerivAt hν (F.t + (ω (F.position z) + 0 * b (F.position z)))
  have hd := h.comp 0 ((((hasDerivAt_id' (0 : ℝ)).mul_const (b (F.position z))).const_add
    (ω (F.position z))).const_add F.t)
  refine ((hd.const_sub 3).const_sub (F.count u)).congr_deriv ?_
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
