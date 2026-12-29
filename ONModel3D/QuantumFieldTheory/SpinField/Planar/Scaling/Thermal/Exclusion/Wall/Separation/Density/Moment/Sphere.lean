module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-! Exterior products of one conformal magnetic law, in the
normalization in which the products were measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

def outside (x : Point 2) (r : Spacing) : Set (Point 2) :=
  {y | r.val < Critical.Interaction.radius (y - x)}

def product (hm : HasProducts Q) (Δ : ℝ) (ha : Within (outside x r) a) :
    outerSpace hm Δ x r :=
  ⟨raw hm a, Current.Lattice.Unique.regionSpace_le_outer hm Δ x r
    (fun _ h => h) (Current.Lattice.Unique.raw_mem hm ha)⟩

variable (hm : HasProducts Q) (hk : RepresentsCompactMoments Q K)
    (hl : ConformalLaw Q Δ) (hc : (magneticExtension K).IsConformal (fun _ => Δ))

include hk hl hc

theorem cross (x : Point 2) (r : Spacing) (a b : Atom) :
    ⟪radial K Δ a.val,radial K Δ b.val⟫ = ⟪reflected hm Δ x r a,placed hm Δ x r b⟫ := by
  rw [real_inner_comm,real_inner_comm (placed hm Δ x r b)]
  exact Stress.Shear.Net.Window.cross hm hk hl hc x r b a

theorem norm (F : outerSpace hm Δ x r) :
    ‖Current.Lattice.Unique.image K hm Δ x r F‖ ≤ ‖F‖ :=
  Stress.Shear.Net.Packet.linear_norm (V := fun b : Atom => radial K Δ b.val) rfl
    (fun a b => (Stress.Shear.Net.Window.reflected_isometry hm hl x r a b).symm)
    (cross hm hk hl hc x r) F

theorem single (ha : Within (outside x r) a) (b : Atom)
    (he : raw hm a = reflected hm Δ x r b) :
    Current.Lattice.Unique.image K hm Δ x r (product hm Δ ha) = radial K Δ b.val :=
  Stress.Shear.Net.Packet.single (V := fun c : Atom => radial K Δ c.val) rfl
    (fun i j => (Stress.Shear.Net.Window.reflected_isometry hm hl x r i j).symm)
    (cross hm hk hl hc x r) _ b he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
