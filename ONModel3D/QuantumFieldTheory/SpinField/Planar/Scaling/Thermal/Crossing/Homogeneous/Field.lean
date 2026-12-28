module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! If every cluster has a positive axial value, compactness bounds
the probe gain of one homogeneous separated law at every radius.
This transfers homogeneity to its full law, with the same exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Selection.Observation (variance)
open Equator.Rigid (line continuousOn_line)
open Equator.Orbit (gain act act_mem deviation deviation_pull)
open Scaling.Dilation (probe)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

private theorem transported (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (s : Spacing) :
    s.val^3 * variance Q (probe s f) * line (act f s Q) 1 =
      s.val ^ (2*Δ - 3) * line Q 1 := by
  have he := h.gain_axis hν hS hf hQ s
  have hg : gain f s Q ^ 2 = s.val^3 * (s.val^3 * variance Q (probe s f)) := by
    rw [gain,mul_pow,deviation_pull,deviation,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),sq,mul_assoc]
    simp only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const]
    rfl
  rw [hg,mul_assoc] at he
  apply mul_left_cancel₀ (pow_ne_zero 3 s.property.ne')
  rw [he,Real.rpow_sub s.property,
    show s.val ^ (3:ℝ) = s.val ^ 3 by norm_num,
    ← mul_assoc (s.val ^ 3),mul_div_cancel₀ _ (pow_ne_zero 3 s.property.ne')]

theorem scales (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hd : Δ < 3/2)
    (hl : ∀ P ∈ clusterLaws ν S f, 0 < line P 1) : Scales Q Δ := by
  obtain ⟨P,hP,hmin⟩ := (Equator.clusterLaws_compact hν hS hf).exists_isMinOn
    ⟨Q,hQ⟩ (continuousOn_line hν hS hf one_pos)
  have hp := hl P hP
  apply h.scales_of_decay hν hS hf hQ
  intro s hs
  have hz : Tendsto (fun i => (s i).val ^ (2*Δ - 3)) atTop (𝓝 0) := by
    rw [show 2*Δ - 3 = -(3 - 2*Δ) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith only [hd] : 0 < 3 - 2*Δ)).comp hs
  have hu := (hz.mul_const (line Q 1)).div_const (line P 1)
  rw [zero_mul,zero_div] at hu
  have hv (i : ℕ) : 0 ≤ (s i).val^3 * variance Q (probe (s i) f) := by
    refine mul_nonneg (pow_nonneg (s i).property.le _) ?_
    simp only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const]
    exact integral_nonneg fun _ => sq_nonneg _
  refine squeeze_zero hv (fun i => (le_div_iff₀ hp).mpr ?_) hu
  rw [← h.transported hν hS hf hQ]
  exact mul_le_mul_of_nonneg_left (hmin (act_mem hν hS hf hQ (s i))) (hv i)

theorem scales_of_visible (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hd : Δ < 3/2)
    (hl : ∀ P ∈ clusterLaws ν S f, 0 < line P 1 → line P 1 < 4 * line P 2) :
    Scales Q Δ :=
  h.scales hν hS hf hQ hd fun _ => all_positive_of_visible hν hS hf hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous
