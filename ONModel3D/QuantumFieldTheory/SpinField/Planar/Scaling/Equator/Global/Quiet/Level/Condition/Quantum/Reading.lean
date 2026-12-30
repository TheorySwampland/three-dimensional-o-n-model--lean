module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Reading

/-! Two collar readings for an arbitrary spin preparation. The
conditional quantum entropies need to converge under digit refinement,
and the true angular marginals of the three measured sets need finite
relative entropy. No condition on the remaining spins is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum

open MeasureTheory Filter UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Equator.Plane (stage data Converges)
open Equator.Prior (flat)
open Equator.Prior.Square (Fine information_limit law_readings exchange)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U Z E D A P Q C W : Finset Sweep.Site}

theorem record_exchange (ht : Converges (data ν) U) (he : E ⊆ U \ Z)
    (hd : D ⊆ U \ (Z ∪ E)) (ha : A ⊆ U \ (Z ∪ E ∪ D))
    (hf : ∀ J ⊆ Z ∪ E ∪ D, Fine ν (flat J)) :
    Plane.profile (data ν) U Z A - Plane.profile (data ν) U (Z ∪ E) A ≤
      Equator.Prior.cmi ν (flat Z) (flat E) (flat D) +
        (Plane.profile (data ν) U (Z ∪ D) A - Plane.profile (data ν) U (Z ∪ D ∪ E) A) := by
  have hl := information_limit (Finset.subset_sdiff.mp he).2.symm
    (Finset.subset_sdiff.mp hd).2.symm hf
  refine le_of_tendsto_of_tendsto ((ht Z A).sub (ht (Z ∪ E) A))
    (hl.add ((ht (Z ∪ D) A).sub (ht (Z ∪ D ∪ E) A))) (.of_forall fun k => ?_)
  have h₁ := Plane.block_mono (le_refl k) he
  have h₂ := Plane.block_mono (le_refl k) hd
  have h₃ := Plane.block_mono (le_refl k) ha
  simp only [Plane.block_sdiff,Plane.block_union] at h₁ h₂ h₃
  simpa only [stage,Plane.block_union] using exchange (data ν) h₁ h₂ h₃

theorem two_readings (ht : Converges (data ν) U) (hf : ∀ J ⊆ Z ∪ C ∪ D, Fine ν (flat J))
    (hz : Z ⊆ U) (hw : W ⊆ U \ Z) (hd : D ⊆ U \ Z) (hq : Q ⊆ U \ Z)
    (hp : P ⊆ W) (hc : C ⊆ W) (hpc : Disjoint P C) (hwd : Disjoint W D)
    (hwq : Disjoint W Q) (hdq : Disjoint D Q) :
    info (Plane.profile (data ν) U) Z P Q ≤ Equator.Prior.cmi ν (flat Z) (flat C) (flat D) +
      2 * Plane.profile (data ν) U (Z ∪ C) P + Plane.profile (data ν) U (Z ∪ D) W :=
  law_readings ht.law hz hw hd hq hp hc hpc hwd hwq hdq
    (record_exchange ht (hc.trans hw) (by grind [Finset.disjoint_left])
      (by grind [Finset.disjoint_left]) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum
end
