module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each physical sample is covered by the same fixed aperture budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Join

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {p x a T t κ K : ℝ}
    {ρ : ProbabilityMeasure ℝ} {n : ℕ}

theorem sample (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (exp x/64))
    (s : ℝ) (ht : t ∈ Icc 0 T) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    |Recover.read (Surface.entropy τ) x a (κ*exp (s+t)) (exp (s+t)) -
        Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)/16| ≤
      (averagePrice p a * (1+outerPrice p x a)) * (budget (Surface.entropy τ) p x (s+t) +
        ∫ v in 0..(T+2), budget (Surface.entropy τ) p x (s+v)) := by
  let u := log (κ*exp (s+t))
  have hk := zero_lt_one.trans hκ.1
  have he : exp u = κ*exp (s+t) := exp_log (mul_pos hk (exp_pos _))
  have hl : s+t ≤ u := by
    rw [← exp_le_exp,he]
    exact le_mul_of_one_le_left (exp_pos _).le hκ.1.le
  have hu : u ≤ s+(T+2) := by
    unfold u
    rw [log_mul hk.ne' (exp_pos _).ne',log_exp]
    linarith only [log_le_sub_one_of_pos hk,hκ.2,ht.2]
  have hn : exp u ≤ 2*exp (s+t) := he.trans_le
    (mul_le_mul_of_nonneg_right hκ.2.le (exp_pos _).le)
  have ht' := le_add_of_nonneg_right (a := s) ht.1
  have hf := outer_window hIn τ hp hx ha ht'
    (show s+t+2 ≤ s+(T+2) by linarith only [ht.2]) hn
  have hd := (abs_nonneg _).trans (hf (1/32) (by norm_num))
  rw [← he]
  exact (average hIn τ hp hx ha ht' hl hu hn hd hf).trans_eq (by ring)

theorem cost (hIn : Surface.Drift.Input) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hT : 0 < T) (hn : 0 < Ratio.mass T n)
    (ha : a ∈ Ioc 0 (exp x/64)) (hK : 0 ≤ K)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hk : ∀ τ : Length.Band, ∀ s, |Probe.test ρ T n s (Recover.read (Surface.entropy τ) x a)| ≤
      K*(1+∫ u in 0..T, budget (Surface.entropy τ) p x (s+u))) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (τ : Length.Band) (s : ℝ),
      |Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| ≤
        C * (1+∫ u in -R..R, budget (Surface.entropy τ) p x (s+u)) := by
  let M := averagePrice p a * (1+outerPrice p x a)
  have hM : 0 ≤ M := mul_nonneg (averagePrice_nonneg hp hx ha)
    (add_nonneg zero_le_one (outerPrice_nonneg hp ha.1))
  refine ⟨1+(16/Ratio.mass T n)*K+(16/Ratio.mass T n)*(M*(1+T)),T+2,
    by positivity,by positivity,fun τ => ?_⟩
  exact Surface.Fixed.Recover.cost hIn τ hp.1 hx hρ hT hn
    (Recover.read_measurable (Surface.strip τ) ha.1.le x) hM hK (hk τ)
    (fun s _ ht _ hκ => sample hIn τ hp hx ha s ht hκ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join
end
