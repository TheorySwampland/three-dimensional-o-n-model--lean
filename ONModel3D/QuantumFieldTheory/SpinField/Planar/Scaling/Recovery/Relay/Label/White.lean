module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

/-! A white-table conditional information bound controls a common
tilted redraw on all joint tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy Critical NonGaussian
open Scaling.Equator.Window
open Ramp.White (same base Sample)
open Scaling.Thermal.Infrared.Panel.Coupling (Refresh finite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X d : ℝ} {A R L : Finset Ramp.Label}

theorem white_uniform {E : Type} [MeasurableSpace E] (w : Refresh same base L E)
    (hν : IsFreeBoundaryState betaChi ν) (hLR : Disjoint L R) (hLA : Disjoint L A)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
