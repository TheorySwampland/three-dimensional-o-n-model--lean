module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Orbit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The cubic column intertwines the spatial and internal actions. A fixed marked input therefore has output in the neutral sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)
    {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "W" => Spin.label u.spectrum u.seed
local notation "H" => u.read M φ
local notation "χ" => u.charge M

open Network.Flow.Mark (inside)
open Network.Flow.Mark.Group (action)
open Free.Fields (acted acted_word acted_locations)
open Recovery.Letter.Restart.Symmetry (Group3)

def rotate (g : Group3) := (Spin.rotate a M u.spectrum 3 g).map φ

theorem expression (w : Family) :
    column M u φ (word J w) = φ (factor M u w) •
      (φ ∘ fun j => outputKernel a M u.spectrum j (tags W w) (region (locations w))) := by
  funext i
  rw [column_word,entryOf,map_mul]
  rfl

variable (hc : u.seed.Cubic)
include hc

theorem intertwine (g : Group3) (w : Family) (hw : Interior w) :
    rotate M u φ g *ᵥ column M u φ (word J w) =
      column M u φ (action J g (word J w)) := by
  have h := u.prepared.available
  have hd := u.prepared.lower.trans u.prepared.upper
  have ht := Spin.output_spatial a M u.spectrum h (e := 3) le_rfl g (tags W w) (tags W (acted g w))
    (fun i => algebraMap ℝ B (g.2.sign (w.2 i).pin.2.2))
    (fun i => Spin.turn_input a M _ _ h hd g (w.2 i).pin.2.2 _ _
      (Spin.rotate_cubic a M _ _ hd hc g _)) (x := locations w) hw.2
  have hu : factor M u (acted g w) = factor M u w := by
    rw [factor,factor,show units χ (acted g w) = units χ w from Free.same_unit a M χ g.2 w]
    rfl
  rw [acted_word,map_smul,expression,expression,Matrix.mulVec_smul,hu,acted_locations]
  funext i
  let v₀ : I₃ → B := fun j => outputKernel a M u.spectrum j (tags W w) (region (locations w))
  have hr : (rotate M u φ g *ᵥ (φ ∘ v₀)) i =
      φ ((Spin.rotate a M u.spectrum 3 g *ᵥ v₀) i) :=
    (φ.toRingHom.map_mulVec _ _ i).symm
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  rw [hr,show Spin.rotate a M u.spectrum 3 g *ᵥ v₀ = _ from ht,
    Pi.smul_apply,smul_eq_mul,map_mul]
  rw [show φ (∏ i, algebraMap ℝ B (g.2.sign (w.2 i).pin.2.2)) = Free.factor J g.2 w
      from Free.factor_map a M φ g.2 w]
  exact mul_left_comm ..

theorem intertwine_inside (g : Group3) {x : Space J} (hx : x ∈ inside J) :
    rotate M u φ g *ᵥ column M u φ x = column M u φ (action J g x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact intertwine M u φ hc g w hw
  | zero => rw [map_zero,map_zero,map_zero,Matrix.mulVec_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,Matrix.mulVec_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,Matrix.mulVec_smul,hx]

theorem fixed {x : Space J} (hx : x ∈ inside J) (he : ∀ g, action J g x = x) (g : Group3) :
    rotate M u φ g *ᵥ column M u φ x = column M u φ x := by
  rw [intertwine_inside M u φ hc g hx,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
