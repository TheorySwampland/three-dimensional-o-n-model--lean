module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Distance

/-! Protect the two normalization points throughout the continuum side region, including the boundary cells outside its discrete approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter Reference Real
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Survey (Index)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {m g j : ℕ}
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Contact.Words t}
    {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A}
    {P : List Signal.Mark} {ε L W δ : ℝ} {d : ℕ} {o : ℤ} {x : Point 2} {c : Site}
local notation "a₀" => Subtype.val (Signal.step F j)


local notation "P₁" => Contact.marks b t j u
local notation "c₁" => Tile.address a₀ (Tile.origin t) x
local notation "c₂" => Tile.address a₀ 0 x
local notation "L₁" => exp (-L*W)
local notation "U₁" => exp (L*W)
local notation "ρ₁" => F.period^o*F.period^j

theorem side (hF : F.period = (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ))
    (h : Expense.Record K g j P₁) (hW : 1 ≤ W) (hu : Ready ε t j u) (i : Index P₁)
    (hb : Tile.Bounds a₀ L₁ U₁ x 0 c₂ 0)
    (hb' : Tile.Bounds a₀ L₁ U₁ x (Tile.axis (Tile.scale b u (Target.numbering b j u i)))
      c₂ (Survey.axis ((P₁).get i).2.1))
    (ha : 2*a₀ ≤ F.period^o)
    (hx : 4*F.period^o ≤ QFTInfra.Foundation.radius x)
    (hy : 4*F.period^o ≤ QFTInfra.Foundation.radius
      (x-Tile.axis (Tile.scale b u (Target.numbering b j u i)))) :
    let e := ((P₁).get i).2.1 * exp (-exclusion F L * W)
    max e ρ₁ ≤ ‖c₂‖ ∧ max e ρ₁ ≤ ‖c₂-Survey.axis ((P₁).get i).2.1‖ := by
  have h₀ := physical_distance hF h hW i hb.lattice.1
  rw [sub_zero] at h₀
  have h₁ := physical_distance hF h hW i hb'.lattice.1
  have hz := Tile.reference_distance hu i ha le_rfl (by rw [mul_one]; exact hx)
    (by rw [mul_one]; exact hy)
  rw [one_mul,zpow_add₀ F.period_pos.ne',zpow_natCast] at hz
  exact ⟨max_le h₀ hz.1,max_le h₁ hz.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
