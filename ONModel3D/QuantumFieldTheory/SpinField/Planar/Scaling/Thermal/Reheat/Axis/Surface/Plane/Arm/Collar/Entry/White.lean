module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Forecast
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Read
import Mathlib.Tactic.Linarith

/-! A single variational optimizer supplies the conditional score
of every finite output partition at a fixed temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy Critical NonGaussian
open Equator.Window
open Recovery.Relay.Label (refresh_uniform measurable_selected integrate_predict planeWeight)
open Ramp.White (same base Sample)
open Scaling.Thermal.Infrared.Panel.Coupling (Refresh finite)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X d : ℝ} {A R L : Finset Ramp.Label}

theorem white_uniform {E : Type} [MeasurableSpace E] (w : Refresh same base L E)
    (hν : IsFreeBoundaryState β ν) (hLR : Disjoint L R) (hLA : Disjoint L A)
    (hd : 0 < d) (hd' : d ≤ 1) (hc : cmi (Ramp.White.H ν X) L A R ≤ d^2/8) :
    ∃ t : Ramp.Dual.Test Sample, Ramp.Dual.Uses same (A ∪ L) t.f ∧ ∀ F : Sample → ℝ,
      Stress.Fixed.Gap.Report.Test F 1 → Ramp.Dual.Uses same (A ∪ R ∪ L) F →
      |(∫ p, F p ∂Ramp.White.law ν X) - ∫ p, w.predict t F p ∂Ramp.White.law ν X| ≤ d := by
  have hi := disjoint_union_left.mpr ⟨hLA.symm,hLR.symm⟩
  have hg : Ramp.Dual.cost same base (Ramp.White.law ν X) (A ∪ R ∪ L) +
      Ramp.Dual.cost same base (Ramp.White.law ν X) A -
      Ramp.Dual.cost same base (Ramp.White.law ν X) (A ∪ R) -
      Ramp.Dual.cost same base (Ramp.White.law ν X) (A ∪ L) ≤ d^2/8 := by
    rw [cmi,Ramp.White.H,Ramp.White.H,Ramp.White.H,Ramp.White.H] at hc
    simp only [union_assoc,union_comm L] at hc
    rw [union_assoc]
    have he := sum_union hi (f := Ramp.White.charge ν X)
    have hh := sum_union hLA.symm (f := Ramp.White.charge ν X)
    rw [union_assoc] at he
    linarith only [hc,he,hh]
  exact refresh_uniform w (finite hν X) subset_union_left hi hd hd' hg

open Equator.Window.Ramp
open Infrared.Panel.Coupling (spins)

local notation "Ω" => SpinConfiguration 2
variable {Y P Z : Finset Site} {U : Ramp.Panel}

theorem white_score (hν : IsFreeBoundaryState β ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8) :
    ∃ t : Dual.Test Sample, Dual.Uses same ((truth Z ∪ U.read) ∪ truth Y) t.f ∧
      ∀ {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
        {g : Ω → I} {F : I → Ω → ℝ},
        Measurable g → DependsOn g (Y : Set Site) →
        (∀ i, Measurable (F i)) → (∀ i σ, |F i σ| ≤ 1) →
        (∀ i, DependsOn (F i) (P : Set Site)) →
        |(∫ σ, F (g σ) σ ∂ν.toMeasure) -
          ∫ σ, ∑ i, F i σ * planeWeight X Y t g i σ ∂ν.toMeasure| ≤ d := by
  have hDis : Disjoint (truth Y) (truth Z ∪ U.read) :=
    disjoint_union_right.mpr ⟨truth_disjoint hYZ,truth_read Y U⟩
  obtain ⟨t,ht,hAll⟩ := white_uniform (spins Y) hν (truth_disjoint hYP) hDis hd hd' hc
  refine ⟨t,ht,fun {I} _ _ _ {g} {F} hg hG hf hF hs => ?_⟩
  let f (p : Sample) := F (g p.1) p.1
  have hm := measurable_selected hg hf
  have hft : Stress.Fixed.Gap.Report.Test f 1 := ⟨hm.comp measurable_fst,fun p => hF _ _⟩
  have hfu : Dual.Uses same ((truth Z ∪ U.read) ∪ truth P ∪ truth Y) f := by
    intro x y he
    have hge : g x.1 = g y.1 := hG fun j hj => he _ (mem_union_right _ ((mem_truth _ _).mpr hj))
    change F (g x.1) x.1 = F (g y.1) y.1
    rw [hge]
    exact hs _ (fun j hj => he _ (mem_union_left _ (mem_union_right _ ((mem_truth _ _).mpr hj))))
  have hz := hAll f hft hfu
  change |(∫ p, F (g p.1) p.1 ∂White.law ν X) -
    ∫ p, (spins Y).predict t (fun p => F (g p.1) p.1) p ∂White.law ν X| ≤ d at hz
  rw [White.spin_integral X ν hm,integrate_predict ν X hYP hg hf hF hs] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
