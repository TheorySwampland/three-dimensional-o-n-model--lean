module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Bad

/-! Use a test of local reports in the whole mixed experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open Magnetic.Joint (bad measurableSet_bad bad_on perturbation)
variable {E : Set Sample} {Q : Finset Site} {j : Tag} {v b c : ℝ}
    {K : Finset White.Tag} {B : Finset Tag}

/-- A test based on a subset of the readings stays observable when
the remaining ones are restored. -/
theorem Exclusion.more (e : Exclusion L Z K B E) (hk : K ⊆ D) (hb : B ⊆ A) :
    Exclusion L Z D A E :=
  ⟨e.measurable, fun p q hs hn hm => e.uses p q hs (fun i hi => hn i (hk hi))
    (fun i hi => hm i (hb hi))⟩

/-- The same event retains its exact probability when extra
magnetic readings are generated with private randomness. -/
theorem Exclusion.forget (e : Exclusion L Z K B E) (ν : Channel.State)
    (X : ℝ) (hb : B ⊆ A) :
    (Magnetic.law ν X A).real E = (Magnetic.law ν X B).real E := by
  have hi : (Magnetic.law ν X A) E = (Magnetic.law ν X B) E := by
    rw [← lintegral_indicator_one e.measurable, ← lintegral_indicator_one e.measurable]
    refine Magnetic.forget ν X hb (measurable_const.indicator e.measurable) ?_
    intro p q h hm
    have he : (p ∈ E) = (q ∈ E) :=
      e.uses p q (fun i _ => congrArg (fun x : White.Sample => x.1 i) h)
        (fun i _ => congrArg (fun x : White.Sample => x.2 i) h) hm
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (he.mp hp)]
      rfl
    rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (fun hq => hp (he.mpr hq))]
  exact congrArg ENNReal.toReal hi

theorem Perturbation.weaken (d : Perturbation ν X U L Z Q D A j v b E)
    {w : ℝ} (hv : v ≤ w) (hb : b ≤ c) :
    Perturbation ν X U L Z Q D A j w c E :=
  ⟨d.observable,d.rare.trans hb,fun p hp =>
    ⟨(d.outside p hp).1.trans hv, fun i => ((d.outside p hp).2 i).trans hv⟩⟩

/-- A bound for the intrinsic test gives both parts of the perturbation. -/
theorem Perturbation.joint (h : History ν U L Z D A)
    (hj : j.2.1 ⊆ U)
    (hb : (Magnetic.law ν X A).real (bad ν X U (L ∪ Z) D A j Q v) ≤ b) :
    Perturbation ν X U L Z Q D A j v b (bad ν X U (L ∪ Z) D A j Q v) :=
  ⟨⟨measurableSet_bad ..,bad_on ν X (L ∪ Z) Q v h.white h.trial hj⟩,hb,
    fun p hp => perturbation ν X U (L ∪ Z) D A p j Q v hp⟩

/-- A local test also suffices when the remaining reports do not
change either posterior channel at the inner wall. -/
theorem Perturbation.extend (d : Perturbation ν X U L Z Q K B j v b E)
    (hk : K ⊆ D) (hb : B ⊆ A)
    (hp : ∀ p ∉ E,
      (∫ y, |Magnetic.nextDensity ν X U (L ∪ Z) D A p Q y -
        Magnetic.nextDensity ν X U (L ∪ Z) ∅ ∅ p Q y| ∂reference 2 Q) ≤ v ∧
      ∀ i, (Magnetic.prediction ν X U (L ∪ Z) D A p j i -
        Magnetic.prediction ν X U (L ∪ Z) ∅ ∅ p j i) ^ 2 ≤ v) :
    Perturbation ν X U L Z Q D A j v b E :=
  ⟨d.observable.more hk hb,(d.observable.forget ν X hb).trans_le d.rare,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
