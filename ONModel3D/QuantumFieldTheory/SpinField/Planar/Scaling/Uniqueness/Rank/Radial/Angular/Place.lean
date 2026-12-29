module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition

/-! A fixed placement and a choice of charges give a slice. Separating
the placement from the signs allows both orientations to share the
same parameter domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

structure Place (s : ℝ) (z : Config 2 n) : Prop where
  good : Good z
  pos : 0 < s
  small : s ≤ 1/4
  lower : ∀ i, 2*s ≤ radius (z i)
  upper : ∀ i, radius (z i) ≤ 1/2

def Place.slice {z : Config 2 n} (h : Place s z) (q : Fin n → Bool) : Slice s :=
  ⟨⟨n,q,z,h.good⟩,h.pos,h.small,h.lower,h.upper⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
