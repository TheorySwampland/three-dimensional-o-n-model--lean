module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Parameter.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each fixed smooth reference test is controlled on the middle
half of the physical visit, with any positive growth exponent. -/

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

set_option maxHeartbeats 900000 in
theorem shifted (s : Scene hν hS hp) (hq : 0 < q) (j : ℕ) :
    ∃ C > (0:ℝ), s.Deep fun z => 0 < s.size z ∧
      ∀ y : ℝ, |y| ≤ s.depth z.L z.R z.j/2 →
        |Equator.Quiet.Profile.smooth ν (deriv (deriv (iteratedDeriv j bump))) ((z.j:ℝ)+y)/2| ≤
          C * (exp (q*(|y|+1)) * s.size z) := by
  have hξ : s.sampleTest.β + s.sampleTest.β < s.R.ξ := s.initial.space
  have hβ : s.sampleTest.β < 1 := by
    linarith only [s.sampleTest.power,hξ,s.R.reading.table.unit]
  obtain ⟨C,hC,η,hη,N,ha⟩ := Frame.Visit.control (E := s.sampleTest) hν s.R.hk
    s.R.rotation s.R.planes s.R.params s.R.fast s.R.small s.R.gain
    (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    hξ s.initial.family inter_subset_right (bump_test j)
  refine ⟨C,hC,s.deep ?_⟩
  intro z hz ht hv
  have hl : Tendsto (fun i => (z i).L) atTop atTop :=
    tendsto_atTop_mono (fun _ => min_le_left ..) ht
  let D := max 0 N
  have ht' := tendsto_atStep hz ht
  filter_upwards [ht.eventually_ge_atTop D,ht'.eventually_ge_atTop (2*(D+2)),
    hv.eventually_le_const hη,hv.eventually_le_const hq,
    hl.eventually (Peak.eventually_slow s.sampleTest.power hβ hq)]
    with i hd hm hr hr' hs
  refine ⟨(hz i).size_pos,fun y hy => ?_⟩
  have hl' (w : Sample) (hw : Sample.Valid s.sampleTest w)
      (hw' : D ≤ w.depth) (hv' : w.ν ≤ (z i).ν) :=
    ha w hw ((le_max_right ..).trans hw') (hv'.trans hr)
  exact Frame.Visit.shifted_derivative (hz i) hr' hs (le_max_left ..) hd hm hC hl' hy

theorem convert_bound (ha : 0 < a) (hs : 0 < C) (hq : 0 < q)
    (hp : q ≤ 2*p') (he : q ≤ η) {v : ℝ}
    (hv : |v| ≤ C*(exp (q*(|log B+t|+1))*a)) :
    |(Unit.total a B p')⁻¹*v| ≤ C*exp q*exp (η*|t|) := by
  have h : 0 < Unit.total a B p' := mul_pos ha (exp_pos _)
  rw [abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h]
  refine hv.trans ?_
  have hx : q*(|log B+t|+1) ≤ 2*p'*|log B| + q + η*|t| := by
    linarith only [mul_le_mul_of_nonneg_left (abs_add_le (log B) t) hq.le,
      mul_le_mul_of_nonneg_right hp (abs_nonneg (log B)),mul_le_mul_of_nonneg_right he (abs_nonneg t)]
  unfold Unit.total Unit.stretch
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) ha.le) hs.le).trans_eq ?_
  rw [exp_add,exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter
end
