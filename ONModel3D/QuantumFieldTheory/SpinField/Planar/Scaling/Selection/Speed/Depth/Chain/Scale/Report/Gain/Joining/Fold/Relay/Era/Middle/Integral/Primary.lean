module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice

/-! Turn continuous separation from each original letter into a common lattice and physical clearance for the joint measured arm. -/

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

theorem primary (hF : F.period = (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ))
    (h : Expense.Record K g j P₁) (hW : 1 ≤ W) (hu : Ready ε t j u)
    (hb : ∀ i : Index P₁, Tile.Bounds a₀ L₁ U₁ x
      (Tile.center u (Target.numbering b j u i)) c₁ ((P₁).get i).1)
    (ha : 2*a₀ ≤ F.period^o)
    (hc : ∀ i : Fin u.toList.length, 4*F.period^o ≤
      QFTInfra.Foundation.radius (x-Tile.center u i)) :
    (∀ i : Index P₁, ((P₁).get i).2.1 * exp (-exclusion F L * W) ≤ ‖c₁-((P₁).get i).1‖) ∧
    (∀ i : Index P₁, ρ₁ ≤ ‖c₁-((P₁).get i).1‖) ∧
    ∀ i ∈ u, 4*(F.period^o/F.ratio.val) <
      QFTInfra.Foundation.radius ((Density.Graph.Limb.lettersAt b t i).1-x) := by
  refine ⟨fun i => physical_distance hF h hW i (hb i).lattice.1,?_,?_⟩
  · intro i
    have hh := Tile.magnetic_distance (b := b) (x := x) hu i ha le_rfl
      (by rw [mul_one]; exact hc _)
    rwa [one_mul,zpow_add₀ F.period_pos.ne',zpow_natCast] at hh
  intro i hi
  obtain ⟨n,rfl⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hi)
  rw [Density.Graph.Limb.lettersAt,Network.Flow.Mark.Book.labels,Cut.label_loc,
    ← neg_sub x _,Stress.Geometry.radius_neg]
  exact (small_radius F o).trans_le (hc n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
