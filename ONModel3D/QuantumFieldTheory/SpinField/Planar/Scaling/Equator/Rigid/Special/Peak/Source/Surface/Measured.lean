module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Localized
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Measurability of the actual constant and annular profiles,
and of the intensity derivative obtained by taking a countable
sequence of forward differences away from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed Motion
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d T ρ : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ}

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem profile (hd : 2 ≤ d) (hT : 0 < T) (hp : 0 < ρ) (n t : ℝ) :
    Measurable (fun z => Cap.profile (unitField (Optics.result A φ d) d) d T z
      (Cap.localized n ρ z) t) := by
  obtain ⟨_,hb⟩ := local_bound n hp
  exact measurable_of_continuousOn_compl_singleton 0
    (profile_continuous h A hρ hd hT continuous_id ((local_smooth n hp).of_le (by simp)) hb t)

theorem slope (hd : 2 ≤ d) (hT : 0 < T) (hh : DifferentiablePair (Optics.result A φ d)) :
    Measurable (sourceSlope (Optics.result A φ d) d T) := by
  let K := constantKernel (unitField (Optics.result A φ d) d)
  obtain ⟨b,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hb : Tendsto b atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hp n).ne'⟩
  refine measurable_of_measurable_on_compl_singleton 0 ?_
  let G (n : ℕ) (z : {z : Point 2 | z ≠ 0}) := (b n)⁻¹ • (K (T + b n) z - K T z)
  refine measurable_of_tendsto_metrizable (f := G) ?_ (tendsto_pi_nhds.mpr fun z => ?_)
  · intro n
    exact (((measurable h A hρ hd (add_pos hT (hp n))).sub
      (measurable h A hρ hd hT)).comp measurable_subtypeVal).const_smul (b n)⁻¹
  exact (hasDerivAt_iff_tendsto_slope_zero.mp (hh.point_derivative d hT z.property)).comp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
