module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Secant
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Locally uniform convergence of the finite-arm comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}

/-- The fixed-arm identification on all realizing sequences implies
uniform convergence on each compact window around a realization. -/
theorem Secant.uniform (H : Secant ν S p δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (n : ℕ) {I : Set ℝ} (hI : IsCompact I) :
    TendstoUniformlyOn (fun i s => H.lattice n (spacing (t i + s)))
      (fun s => H.field n (Orbit.timeAct p s P)) atTop I := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, ha, hl⟩
  have hc := (H.continuous_field hν hS hp n).comp_continuous
    (Orbit.continuous_timeAct hν hS hp hP) (Orbit.timeAct_mem hν hS hp hP)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hI).mp
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun s _ => ?_
  apply tendsto_of_seq_tendsto
  intro z hz
  have hu := hz.snd.mono_right nhdsWithin_le_nhds
  have htime : Tendsto (fun j => t (z j).1 + (z j).2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (s - 1) (ht.comp hz.fst))
    filter_upwards [hu.eventually_const_le (sub_one_lt s)] with j hj
    exact add_le_add_right hj _
  have hb : Vanishing (fun j => spacing (t (z j).1 + (z j).2)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hm := Orbit.tendsto_timeAct hν hS hp (ht.comp hz.fst) (hl.comp hz.fst) hu
  exact (((hc.tendsto s).comp hu).prodMk_nhds
    (H.limit _ _ hb hm n)).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
