module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Partition

/-! The exterior record is a finite partition outside a large cube. Its whole
absolute mixing error is bounded by one resampling error in the pure Gibbs state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set StatisticalMechanics PhaseDiagram Function
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming weight → bitMass
open Plane (Bit data place)
open Plane.Bridge (Row Config hit area measurable_hit row_weight place_inj)
open NonGaussian (betaChi)

namespace Exterior

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

private theorem outer (hg : IsGibbsState betaChi ν) (x : Row s)
    (F : C(Config, ℝ)) (r : ℕ)
    (hF : ∀ z : Row t, (∫ σ in hit z, F σ ∂ν.toMeasure) = jointWeight (data ν) x z)
    (ht : Disjoint (area t) (box r)) :
    drift (data ν) x t ≤
      ∫ σ, |resample betaChi (box r) F σ - bitMass (data ν) x| ∂ν.toMeasure := by
  let G := fun σ => resample betaChi (box r) F σ - bitMass (data ν) x
  have hi : Integrable G ν.toMeasure :=
    ((continuous_resample _ _ F).sub continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp : (univ : Set Config) = ⋃ z : Row t, hit z := by
    exact Set.eq_univ_of_forall (fun σ => mem_iUnion.mpr
      ⟨UniqueCFT.Entropy.readPattern t (Plane.word σ), rfl⟩) |>.symm
  have hd : Pairwise (Disjoint on fun z : Row t => hit z) := by
    intro z y hne
    exact Set.disjoint_left.mpr fun σ hz hy =>
      hne (Eq.trans (show UniqueCFT.Entropy.readPattern t (Plane.word σ) = z from hz).symm hy)
  rw [← setIntegral_univ, hp, integral_iUnion_fintype measurable_hit hd
    (fun _ => hi.abs.integrableOn)]
  refine Finset.sum_le_sum fun z _ => ?_
  have hf := restricted hg z ht F.continuous.measurable
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw] at hf
  rw [← hF, hf, show bitMass (data ν) z = ν.toMeasure.real (hit z) from row_weight ν z, mul_comm, ← smul_eq_mul,
    ← setIntegral_const, ← integral_sub
      ((continuous_resample _ _ F).integrable_of_hasCompactSupport
        (.of_compactSpace _)).integrableOn (integrable_const _)]
  exact abs_integral_le_integral_abs

theorem spatial (hν : IsFreeBoundaryState betaChi ν) : Spatial (data ν) := by
  intro s x ε hε
  have h := NonGaussian.Threshold.state_of_free hν
  obtain ⟨F,hF,hz⟩ := local_event h.gibbs x
  obtain ⟨r,hr⟩ := Stiffness.Window.exists_resample_near h.pure h.gibbs F hε
  rw [hF] at hr
  let D := box r ∪ area s
  refine ⟨D.preimage place place_inj.injOn, fun t ht => ?_⟩
  have hd : Disjoint (area t) D := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ht j hj (Finset.mem_preimage.mpr hi')
  exact (outer h.gibbs x (observe F) r (hz (hd.mono_right Finset.subset_union_right))
    (hd.mono_right Finset.subset_union_left)).trans hr

theorem bit_decay (hν : IsFreeBoundaryState betaChi ν) :
    ExteriorDecay (regionEntropy (data ν)) :=
  ((spatial hν).decouples (Plane.Weight.free_pair hν)).decay

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
