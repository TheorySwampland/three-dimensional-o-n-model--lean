module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Realized

/-! The thermal chart carries both weighted resets and their actions on all coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical

open Critical Filter MeasureTheory
open Equator.Loop.Time.Light (Index)
open Equator.Plane.Bridge (Config)
open Planar.Recovery.Plane.Arm.Product (Code)
open Planar.Recovery.Plane.Arm.Product.Physical (Factors)
open Collar (Joint)
open Reset (Ringed weighted)

structure Realized {Ξ : Type*} [MeasurableSpace Ξ] (β : ℕ → Length.Band) (ρ : Measure Ξ)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (a : ℕ → Spacing) (U : Ultrafilter ℕ) (μ : FieldLaw 2) (V : Ultrafilter Index) {X Y Z Z' : Set ℂ}
    (hX : Ringed X Y Z) (hY : Ringed Y X Z') where
  I : Joint β ρ π G a U μ V hX.disjoint
  factors : Factors
  first : Lp ℂ 2 (factors.table I.q).law →L[ℂ] Lp ℂ 2 (factors.table I.q).law
  second : Lp ℂ 2 (factors.table I.q).law →L[ℂ] Lp ℂ 2 (factors.table I.q).law
  first_ae : ∀ (f : Lp ℂ 2 (factors.table I.q).law) (g : Code × Code × Code → ℂ),
    ⇑f =ᵐ[(factors.table I.q).law] g → ⇑(first f) =ᵐ[(factors.table I.q).law] (factors.table I.q).left g
  second_ae : ∀ (f : Lp ℂ 2 (factors.table I.q).law) (g : Code × Code × Code → ℂ),
    ⇑f =ᵐ[(factors.table I.q).law] g → ⇑(second f) =ᵐ[(factors.table I.q).law] (factors.table I.q).right g
  first_embed : ∀ f : Lp ℂ 2 (factors.table I.q).law,
    weighted β V a X Z Y hX.hole_ring (I.ι (factors.slots I.q f)) = I.ι (factors.slots I.q (first f))
  second_embed : ∀ f : Lp ℂ 2 (factors.table I.q).law,
    weighted β V a Y Z' X hY.hole_ring (I.ι (factors.slots I.q f)) = I.ι (factors.slots I.q (second f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
