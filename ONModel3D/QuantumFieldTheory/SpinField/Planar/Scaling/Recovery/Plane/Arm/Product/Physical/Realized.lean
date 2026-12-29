module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Embed

/-! The conditional coordinates of two holes together with the operators of
their two weighted resets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Loop.Time.Lower.Frame (twoSlots)
open Scaling.Equator.Plane.Bridge (Config)
open Collar (Joint)
open Reset (Ringed Table weighted)

/-- Strictly positive functions of the codes of the two holes. -/
structure Factors where
  first : Code → ℝ
  second : Code → ℝ
  measurable_first : Measurable first
  measurable_second : Measurable second
  mem_first : ∀ c, 0 < first c ∧ first c ≤ 1
  mem_second : ∀ c, 0 < second c ∧ second c ≤ 1

/-- The table with these factors over the conditional laws of a chart. -/
abbrev Factors.table (F : Factors) (q : Chart (Fin 2) Code Code) : Table Code Code Code :=
  Reset.table q F.measurable_first F.measurable_second F.mem_first F.mem_second

/-- Functions of the three codes as functions of the chart. -/
abbrev Factors.slots (F : Factors) (q : Chart (Fin 2) Code Code) : Lp ℂ 2 (F.table q).law ≃ₗᵢ[ℂ] q.space :=
  twoSlots q (F.table q) rfl rfl rfl

structure Realized {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (a : ℕ → Spacing) (U : Ultrafilter ℕ) (μ : FieldLaw 2) (V : Ultrafilter Index) {X Y Z Z' : Set ℂ}
    (hX : Ringed X Y Z) (hY : Ringed Y X Z') where
  I : Joint ρ π G a U μ V hX.disjoint
  factors : Factors
  first : Lp ℂ 2 (factors.table I.q).law →L[ℂ] Lp ℂ 2 (factors.table I.q).law
  second : Lp ℂ 2 (factors.table I.q).law →L[ℂ] Lp ℂ 2 (factors.table I.q).law
  first_ae : ∀ (f : Lp ℂ 2 (factors.table I.q).law) (g : Code × Code × Code → ℂ),
    ⇑f =ᵐ[(factors.table I.q).law] g → ⇑(first f) =ᵐ[(factors.table I.q).law] (factors.table I.q).left g
  second_ae : ∀ (f : Lp ℂ 2 (factors.table I.q).law) (g : Code × Code × Code → ℂ),
    ⇑f =ᵐ[(factors.table I.q).law] g → ⇑(second f) =ᵐ[(factors.table I.q).law] (factors.table I.q).right g
  first_embed : ∀ f : Lp ℂ 2 (factors.table I.q).law,
    weighted V a X Z Y hX.hole_ring (I.ι (factors.slots I.q f)) = I.ι (factors.slots I.q (first f))
  second_embed : ∀ f : Lp ℂ 2 (factors.table I.q).law,
    weighted V a Y Z' X hY.hole_ring (I.ι (factors.slots I.q f)) = I.ι (factors.slots I.q (second f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
