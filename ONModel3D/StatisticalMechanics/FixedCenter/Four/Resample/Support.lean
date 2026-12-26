module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Law

/-! Almost-sure bounds for the new sample, keeping the same physical noise columns on all retained edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Five.Angular (Flow)
open Leaf (Side)
open scoped ENNReal

variable [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Graph N V E) (t : E → ℝ) {C K R a b : ℝ}

omit [Fintype V] [DecidableEq E] in
theorem measurable_good (m : ℕ) (C R : ℝ) :
    MeasurableSet {ω : World N V E m | Label.Good C R ω} := by
  simp only [Label.Good,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_le
      ((Mesh.continuous_maximum i).measurable.comp measurable_snd) measurable_const)

variable {G t} [DecidableEq V]

namespace Valid
variable (h : Valid G t m Δ C R)
include h

theorem active (K : ℝ) (I : Finset E) :
    ∀ᵐ p ∂Reload.part G m Δ C R (select G t Δ C K R) I,
      Label.Good C R (Fill.replaceWorld G I p.1 p.2) := by
  rw [Reload.part,ae_withDensity_iff (f := fun p : World N V E m × World N V E m =>
    ENNReal.ofReal (select G t Δ C K R p.1 I))
    (((plan G t C K R h.size m).measurable I).comp measurable_fst).ennreal_ofReal]
  have ha : ∀ᵐ y ∂Fill.refill G m Δ C R I, Fill.worldWeight G Δ C R I y ≠ 0 := by
    rw [Fill.refill,ae_withDensity_iff
      (Fill.measurable_worldWeight G m Δ C R I).ennreal_ofReal]
    exact ae_of_all _ fun y hy hz => hy (by simp [hz])

  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with p hp hq
  have hs : select G t Δ C K R p.1 I ≠ 0 := fun he => hq (by simp [he])
  exact Label.good_replace G h.radius (select_witness G t C K R hs).choose_spec hp

theorem joined (K : ℝ) :
    ∀ᵐ z ∂joint G t m Δ C K R, Label.Good C R (Reload.out G z) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  change ∀ᵐ z ∂Reload.base G m Δ C R (select G t Δ C K R), Label.Good C R (Reload.out G z)
  rw [Reload.base,Measure.ae_sum_iff]
  intro I
  have hm : Measurable fun p : World N V E m × World N V E m => (p.1,I,p.2) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  rw [ae_map_iff (p := fun z => Label.Good C R (Reload.out G z))
    hm.aemeasurable ((Reload.measurable_out G m) (measurable_good m C R))]
  exact h.active K I

theorem good (K : ℝ) : ∀ᵐ ω ∂law G t m Δ C K R, Label.Good C R ω := by
  rw [law,Reload.law,ae_map_iff (Reload.measurable_out G m).aemeasurable (measurable_good m C R)]
  exact h.joined K

end Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
