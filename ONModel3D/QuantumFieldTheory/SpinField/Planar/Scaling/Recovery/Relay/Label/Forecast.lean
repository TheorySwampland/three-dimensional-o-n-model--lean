module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.White

/-! Integrating the actual white noise leaves a probability vector
that reads only the finite bottom record and the screen spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory StatisticalMechanics Critical NonGaussian
open Scaling.Equator.Window Ramp
open Ramp.White (same base Sample)
open Scaling.Thermal.Infrared.Panel.Coupling (spins)
local notation "Ω" => SpinConfiguration 2

variable {X : ℝ} {Z Y : Finset Site} {U : Ramp.Panel}
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {g : Ω → I} {t : Dual.Test Sample}

def planeWeight (X : ℝ) (Y : Finset Site) (t : Dual.Test Sample)
    (g : Ω → I) (i : I) (σ : Ω) : ℝ :=
  ∫ w, probability (spins Y) t (g ∘ Prod.fst) i (White.record X (σ,w)) ∂White.noise

omit [Fintype I] in
theorem planeWeight_measurable (hg : Measurable g) (i : I) :
    Measurable (planeWeight X Y t g i) :=
  (((probability_measurable (spins Y) t (hg.comp measurable_fst) i).comp
    (White.measurable_record X)).stronglyMeasurable.integral_prod_right'
    (ν := White.noise)).measurable

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem planeWeight_nonneg (i : I) (σ : Ω) : 0 ≤ planeWeight X Y t g i σ :=
  integral_nonneg fun _ => probability_nonneg ..

theorem probability_bound (hg : Measurable g) (i : I) (p : Sample) :
    |probability (spins Y) t (g ∘ Prod.fst) i p| ≤ 1 := by
  rw [abs_of_nonneg (probability_nonneg ..)]
  calc
    _ ≤ ∑ j, probability (spins Y) t (g ∘ Prod.fst) j p :=
      single_le_sum (fun j _ => probability_nonneg ..) (mem_univ i)
    _ = 1 := probability_sum (spins Y) t (hg.comp measurable_fst) p

theorem planeWeight_sum (hg : Measurable g) (σ : Ω) : ∑ i, planeWeight X Y t g i σ = 1 := by
  have hi (i : I) :
      Integrable (fun w => probability (spins Y) t (g ∘ Prod.fst) i (White.record X (σ,w)))
        White.noise := by
    have hw := ((probability_measurable (spins Y) t (hg.comp measurable_fst) i).comp
      (White.measurable_record X)).comp ((measurable_const (a := σ)).prodMk measurable_id)
    exact integrable_bound hw (.of_forall fun w => probability_bound hg i (White.record X (σ,w)))
  simp only [planeWeight]
  rw [← integral_finsetSum _ fun i _ => hi i]
  simp only [probability_sum (spins Y) t (hg.comp measurable_fst),integral_const,probReal_univ,one_smul]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem planeWeight_local
    (ht : Dual.Uses same ((truth Z ∪ U.read) ∪ truth Y) t.f)
    (hg : DependsOn g (Y : Set Site)) (i : I) :
    DependsOn (planeWeight X Y t g i) ((Z ∪ U.support : Finset Site) : Set Site) := by
  intro σ τ he
  apply integral_congr_ae
  refine .of_forall fun w => probability_uses (spins Y) t ht
    (fun p q hp => hg fun j hj => hp _ ((mem_truth _ _).mpr hj)) i _ _ ?_
  intro j hj
  rcases mem_union.mp hj with hh | hh
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact he x (mem_union_left _ hx)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  change White.signal X (x,U.weight x) σ + w (x,U.weight x) =
    White.signal X (x,U.weight x) τ + w (x,U.weight x)
  simp only [White.signal,Channel.signal,he x (mem_union_right _ hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
