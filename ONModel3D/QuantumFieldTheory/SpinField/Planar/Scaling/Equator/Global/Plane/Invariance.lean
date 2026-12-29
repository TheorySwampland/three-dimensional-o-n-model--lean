module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
public import UniqueCFT.Entropy.Inner.Reflection
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.FinCases

/-! # Planar symmetries of the angular entropy

A spatial permutation moves the site index of every digit, preserving
the digit index. Relabel the finite reduced states before taking the
limit over the number of digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (free_at_chi state_at_chi betaChi_pos)
open Stiffness.Markov (reindex mirror mirror_preserving)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem invariant (e : Equiv.Perm Sweep.Site) {T : SpinConfiguration 2 → SpinConfiguration 2}
    (ht : MeasurePreserving T ν.toMeasure ν.toMeasure)
    (he : ∀ σ x, T σ (place x) = σ (place (e x))) (A : Finset Sweep.Site) :
    entropy ν (A.map e.toEmbedding) = entropy ν A := by
  let p := e.prodCongr (Equiv.refl ℕ)
  have hp : CylinderInvariant (data ν) p := by
    intro s x
    have hf : Measurable (fun ω : Bit → Bool => ω ∘ p) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hx := measurableSet_cylinder x
    have hw : (fun ω : Bit → Bool => ω ∘ p) ∘ word = word ∘ T := by
      funext σ i
      exact congrArg (digit i.2) (he σ i.1).symm
    rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,measureReal_def,
      Measure.map_apply measurable_word (hf hx),Measure.map_apply measurable_word hx,
      ← Set.preimage_comp,hw,Set.preimage_comp,ht.measure_preimage (measurable_word hx).nullMeasurableSet]
  unfold entropy
  refine congrArg (limUnder atTop) (funext fun k => ?_)
  have hb : block k (A.map e.toEmbedding) = (block k A).map p.toEmbedding := by
    ext i
    rw [mem_block,Finset.mem_map,Finset.mem_map]
    constructor
    · rintro ⟨⟨j,hj,h⟩,hi⟩
      change e j = i.1 at h
      exact ⟨(j,i.2),mem_block.mpr ⟨hj,hi⟩,Prod.ext h rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j.1,(mem_block.mp hj).1,rfl⟩,(mem_block.mp hj).2⟩
  rw [hb,regionEntropy,hp.localState_reindex,entropy_reindex,regionEntropy]

theorem translation (hν : IsFreeBoundaryState betaChi ν) :
    TranslationInvariant (entropy ν) := by
  have hs : IsTranslationInvariant ν := by
    rw [free_unique hν free_at_chi]
    exact state_at_chi.stationary
  intro v A
  rw [show A.image (fun x => x + v) = A.map (Equiv.addRight v).toEmbedding from
    (Finset.map_eq_image (Equiv.addRight v).toEmbedding A).symm]
  refine invariant _ (hs (place v)) (fun σ x => congrArg σ ?_) A
  funext i
  fin_cases i <;> simp [place,add_comm]

theorem reflection (hν : IsFreeBoundaryState betaChi ν) :
    Sweep.Inner.FlipInvariant (entropy ν) := by
  have h : Stiffness.IsPhase betaChi ν := by
    refine ⟨by rw [free_unique hν free_at_chi]; exact state_at_chi.stationary,
      free_isGibbs hν,?_⟩
    rw [magnetization_free hν,norm_zero,state_at_chi.zero]
  intro A
  refine invariant _ (mirror_preserving betaChi_pos h 2 0) ?_ A
  intro σ x
  change σ (Function.update (place x) 2 (2*0 - place x 2)) = _
  apply congrArg σ
  funext i
  fin_cases i <;> simp [place,Sweep.Inner.horizontalFlip,Function.update]

theorem strip (hν : IsFreeBoundaryState betaChi ν) :
    Sweep.StripEntropy (entropy ν) (entropy ν {0}) :=
  (box hν).entropy (translation hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
