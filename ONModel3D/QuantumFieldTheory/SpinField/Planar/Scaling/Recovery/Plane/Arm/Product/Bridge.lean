module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! The two embeddings after the change of density.
The ambient space contains the physical sector and the functions
of the conditional records, before their ranges are identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {q : Chart I C X}

abbrev Chart.space (q : Chart I C X) := Lp ℂ 2 q.law

/-- The conditional record on a single side, including the common record. -/
def Chart.side (q : Chart I C X) (i : I) (s : Set (C × X)) (hs : MeasurableSet s) :
    q.space →L[ℂ] q.space :=
  cut q.law ((fun z => (z.1, z.2 i)) ⁻¹' s)
    ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hs)

structure Bridge (q : Chart I C X) (H K : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  p : H →ₗᵢ[ℂ] K
  ι : q.space →ₗᵢ[ℂ] K

namespace Bridge

variable (B : Bridge q H K)

/-- Compression of a conditional function to the physical sector. -/
def read : q.space →L[ℂ] H :=
  B.p.toContinuousLinearMap.adjoint.comp B.ι.toContinuousLinearMap

/-- The physical projection compressed to the conditional functions. -/
def shadow : q.space →L[ℂ] q.space := B.read.adjoint.comp B.read

/-- Products of a microscopic exterior multiplier and a conditional function. -/
def products (Z : Set (K →L[ℂ] K)) : Set K :=
  {x | ∃ w ∈ Z, ∃ f, w (B.ι f) = x}

/-- The two side actions, product approximation, and compression of the
microscopic exterior functions. The latter is only needed on physical inputs. -/
structure Source (Z : Set (K →L[ℂ] K)) : Prop where
  side : ∀ i s (hs : MeasurableSet s), Commute B.shadow (q.side i s hs)
  span : Set.range B.p ⊆ (Submodule.span ℂ (B.products Z)).topologicalClosure
  exterior : ∀ w ∈ Z, ∀ f, B.ι f ∈ Set.range B.p →
    ∃ g, ∀ ξ, ⟪w (B.ι f), B.p ξ⟫_ℂ = ⟪B.ι g, B.p ξ⟫_ℂ

theorem read_inner (f : q.space) (x : H) :
    ⟪B.read f, x⟫_ℂ = ⟪B.ι f, B.p x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left B.p.toContinuousLinearMap _ _

theorem inner_read (f : q.space) (x : H) :
    ⟪x, B.read f⟫_ℂ = ⟪B.p x, B.ι f⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right B.p.toContinuousLinearMap _ _

theorem shadow_inner (f g : q.space) : ⟪f, B.shadow g⟫_ℂ = ⟪B.read f, B.read g⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right B.read _ _

theorem read_physical (x : H) : B.p.toContinuousLinearMap.adjoint (B.p x) = x :=
  congrArg (fun T : H →L[ℂ] H => T x) B.p.adjoint_comp_self

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
