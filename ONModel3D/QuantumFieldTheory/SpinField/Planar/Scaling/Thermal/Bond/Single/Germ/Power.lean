module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Spin

/-! The finite family of nearest bonds used to compare a fixed dipole.
The same family and constant serve every exterior pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


/-- The uncentered spin product at arbitrary sites. -/
def link (p q : Site) : Observable := ⟨_,continuous_spin_inner 2 p q⟩

theorem link_read (p q : Site) (σ : SpinConfiguration 2) :
    link p q σ = ⟪(σ p).val,(σ q).val⟫_ℝ := rfl

theorem link_step (e : LatticeBond) : link e.1 (target e) = bondValue 2 e := rfl

def mixedCov (ν : Bond.State) (X Y : Observable) :=
  ∫ σ, Infrared.center ν X σ * Y σ ∂ν.toMeasure

def Comparison (ν : Bond.State) (I : Finset Site) (δ : ℝ) : Prop :=
  ∃ (E : Finset LatticeBond) (C : ℝ), 0 < C ∧
    ∀ p ∈ I, ∀ q ∈ I, ∀ x y : Site,
      mixedCov ν (link p q) (link x y) ≤
        C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (link x y))^(1-δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
