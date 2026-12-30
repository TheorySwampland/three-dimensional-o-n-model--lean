module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Moment
import Mathlib.Tactic.Ring

/-! A smooth point test can be carried by the full conformal motion
before letting its radius decrease. The complete integral has the
same limit as the annular logarithmic variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

def unitProbe (F : PairField) (d s ε n h : ℝ) :=
  ∫ u, ∫ p, Cap.window n p * unitMoment F d s ε 0 p u (probe h p) ∂volume ∂duration

def trajectory (P : LengthPair) (t s ε n h : ℝ) :=
  ∫ u, ∫ x, Cap.window n (atPoint s x) *
      physicalMoment P t s ε x u (probe h (atPoint s x)) ∂volume ∂duration

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {P : LengthPair}
    {d t s ε C n h : ℝ}

theorem change_trajectory (hd : d ≠ 0) (hs : 0 < s) (hh : 0 < h)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x u) (multiplier t s x u))
    (ε n : ℝ) :
    trajectory P t s ε n h = s ^ (3/2 : ℝ) * unitProbe (unitField P d) d s ε n h := by
  rw [unitProbe, ← integral_const_mul, trajectory]
  refine integral_congr_ae ?_
  filter_upwards [time_inside] with u hu
  exact change_probe hd hs hu.1 (probe_smooth hh) (hc u hu) ε n

namespace Representation

variable (r : Representation F d (s ^ (-(d/2))) ε C K m)

include r

theorem window_moment (hh : 0 < h) (B : ProbeBound n h) (u : ℝ) (p : Point 2) :
    Cap.window n p * unitMoment F d s ε 0 p u (probe h p) =
      ∫ z, testedPulse K m ε n h ((u,p),z) := by
  rw [unitMoment, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [testedPulse, pulse, speedTest]
  by_cases hp : Cap.window n p = 0
  · simp only [hp, zero_mul]
  have he : Cap.outside ε z * Cap.slope F d (s ^ (-(d/2))) z (probe h p) =
      tested K m ε h p z := r.response _ _ (probe_smooth hh _) (B.fixed _ hp)
  rw [← he]
  ring

theorem unit_probe (hh : 0 < h) (H : WindowBound n) (hd : h ≤ H.δ) :
    unitProbe F d s ε n h = average K m ε n h 0 := by
  obtain ⟨B⟩ := Diagonal.probe_bound H hh hd
  have hi := r.tested_integrable B
  have hu : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hm := r.mass_integrable H measurable_snd (shift_measurable h) hu sampling_time
    (within_shift hh.le hd)
  have hp := r.part_integrable H measurable_snd (shift_measurable h) hu sampling_time
    (within_shift hh.le hd)
  unfold sampling at hm hp
  calc
    unitProbe F d s ε n h = ∫ v, testedPulse K m ε n h v ∂(duration.prod volume).prod volume := by
      rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
      simp only [unitProbe, r.window_moment hh B]
    _ = _ := by
      rw [integral_prod_symm _ hi, average, amount, sampling, double_order hm hp]
      refine integral_congr_ae ?_
      filter_upwards [hi.prod_left_ae, speed_ae n] with z hz he
      rw [integral_prod _ hz]
      refine integral_congr_ae ?_
      filter_upwards [he] with u hu'
      exact r.probe_speed B z hh hu'

end Representation

theorem trajectory_limit (hd : d ≠ 0) (hs : 0 < s)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x u) (multiplier t s x u))
    (r : Representation (unitField P d) d (s ^ (-(d/2))) ε C K m) (n : ℝ) :
    Tendsto (trajectory P t s ε n) (𝓝[>] (0 : ℝ))
      (𝓝 (s ^ (3/2 : ℝ) * average K m ε n 0 0)) := by
  obtain ⟨H⟩ := window_bound n
  refine ((r.probe_limit n).const_mul (s ^ (3/2 : ℝ))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT H.gap] with h hh
  rw [change_trajectory hd hs hh.1 hc, r.unit_probe hh.1 H hh.2]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
