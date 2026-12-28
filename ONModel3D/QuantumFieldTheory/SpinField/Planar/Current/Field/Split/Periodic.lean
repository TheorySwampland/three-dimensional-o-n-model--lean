module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Leg

/-! Insert the constant field graph in the two-visit inequality. Wick
bounds only the intervening kernel, so the mixed leg remains available
to be summed on both sides after the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt gap level mean_level integral_fieldLaw_eq_mean)
open FixedCenter.Large.Temperature (two)
open Critical.Activation (fieldState)
open scoped Topology

variable {h : ℝ} {L : Side}

theorem periodic_pair (hh : 0 ≤ h) (x y : Cube L) :
    pair (rotor L hh) x y = two (N := 2) betaChi (project L) 0 h (y-x) := by
  rw [← FixedCenter.Large.Temperature.mean_inner,
    FixedCenter.Large.Temperature.mean_inner_eq _ _ _ (a := 1) (by decide),
    pair,Average.Rotor.read,XY.fourier_eq]
  rfl

theorem periodic_cross (hh : 0 ≤ h) (x y : Cube L) :
    between (rotor L hh) 0 x y ≤ level (N := 2) betaChi (project L) 0 h *
      (two (N := 2) betaChi (project L) 0 h (y-x) +
        two (N := 2) betaChi (project L) 0 h x) := by
  have ht := between_le (rotor L hh) 0 x y
  have he : pair (rotor L hh) x 0 = pair (rotor L hh) 0 x := by
    rw [pair,pair,Average.Rotor.read,Average.Rotor.read,
      ← XY.Current.fourier_inv _ _ (XY.evaluation x / XY.evaluation 0),inv_div]
  rw [he,periodic_pair,periodic_pair,sub_zero,Average.Rotor.moment_one,Average.Rotor.moment_one,
    rotor_spin,show Average.Rotor.X (0 : Cube L) = fun σ => (σ 0).val 0 from rfl,
    show Average.Rotor.X y = fun σ => (σ y).val 0 from rfl,mean_level,mean_level] at ht
  rwa [mul_add]

theorem periodic_second (hh : 0 ≤ h) (hm : 0 < level (N := 2) betaChi (project L) 0 h)
    (s : Finset (Cube L)) :
    (∑ x ∈ s, (rotor L hh).mixed 0 x * mark (rotor L hh) 0 x) ^ 2 ≤
      4 * gap (N := 2) betaChi (project L) 0 1 h *
        ∑ x ∈ s, ∑ y ∈ s, (rotor L hh).mixed 0 x *
          (level (N := 2) betaChi (project L) 0 h *
            (two (N := 2) betaChi (project L) 0 h (y-x) +
             two (N := 2) betaChi (project L) 0 h x)) * mark (rotor L hh) 0 y := by
  let R := rotor L hh
  have hm' : 0 < R.moment 0 1 := (periodic_level L hh).symm ▸ hm
  rw [← periodic_moment L hh]
  refine (second R 0 hm' s).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (mul_nonneg (by norm_num) (R.read_nonneg _)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (periodic_cross hh x y) (R.read_nonneg _)) (R.read_nonneg _)

theorem mark_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => mark (rotor L hh.le) 0 (project L x)) atTop (𝓝 (leg h x)) := by
  have hm := Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0
  refine ((((harmonic_limit hh).mul hm).add (response_limit hh x)).add (mixed_limit hh x)).congr
    fun L => ?_
  exact (periodic_leg hh.le (project L x)).symm

theorem pair_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => pair (rotor L hh.le) 0 (project L x)) atTop
      (𝓝 (twoPoint (state h) x)) :=
  (two_limit hh x).congr fun L => (periodic_ordinary hh.le (project L x)).symm

theorem same_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => (rotor L hh.le).mixed 0 (project L x)) atTop (𝓝 (same h x)) := by
  refine (Field.same_limit hh x).congr fun L => ?_
  rw [Average.Rotor.mixed_charge,rotor_spin]

theorem triple_limit (hh : 0 < h) (x y : Site) :
    Tendsto (fun L : Side => triple (rotor L hh.le) 0 (project L x) (project L y)) atTop
      (𝓝 (Bridge.fourPoint (state h) x y 0 0)) := by
  have hc (z : Site) : Continuous (fun σ : SpinConfiguration 2 => XY.point (σ z)) :=
    XY.point.continuous.comp (continuous_apply z)
  have hF : Continuous fun σ : SpinConfiguration 2 =>
      XY.re (XY.point (σ x) * XY.point (σ y) / (XY.point (σ 0) * XY.point (σ 0))) :=
    XY.continuous_re.comp (((hc x).mul (hc y)).div' ((hc 0).mul (hc 0)))
  refine (((Bridge.continuous_fourPoint x y 0 0).tendsto _).comp (state_limit hh)).congr
    fun L => ?_
  simp only [Function.comp_apply,Bridge.fourPoint,fieldState]
  rw [integral_periodLaw _ _ hF,integral_fieldLaw_eq_mean,triple,Average.Rotor.read_spin,rotor_spin]
  simp only [extendPeriod,map_zero]
  refine congrArg _ (funext fun σ => ?_)
  change _ = XY.re (XY.point (σ (project L x)) * XY.point (σ (project L y)) /
    XY.point (σ 0) ^ 2)
  rw [sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
end
