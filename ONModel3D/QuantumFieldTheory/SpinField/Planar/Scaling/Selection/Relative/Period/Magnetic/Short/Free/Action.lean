module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Cube

/-! Both signed color changes and rotations of physical space act on the same stationary word functional before any cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open Recovery.Letter.Restart.Symmetry (Group3 point)
open Spin (turn_input rotate_cubic)

def acted (g : Group3) (w : Family) : Family :=
  ⟨w.1,fun i => .inl (point g.1 (w.2 i).pin.1,(w.2 i).pin.2.1,g.2.perm (w.2 i).pin.2.2)⟩

theorem acted_locations (g : Group3) (w : Family) :
    locations (acted g w) = Spin.action g (locations w) := by
  funext i
  change point g.1 (w.2 i).pin.1 = point g.1 (w.2 i).center
  cases w.2 i <;> rfl

theorem acted_moment (hc : u.seed.Cubic) (g : Group3) (w : Family)
    (hw : Function.Injective (locations w)) :
    moment a M W χ w = factor B g.2 w * moment a M W χ (acted g w) := by
  have h := u.prepared.available
  have hd := u.prepared.lower.trans u.prepared.upper
  have ht := Spin.kernel_cube a M h g (tags W w) (tags W (acted g w))
    (fun i => algebraMap ℝ B (g.2.sign (w.2 i).pin.2.2))
    (fun i => turn_input a M _ _ h hd g (w.2 i).pin.2.2 _ _
      (rotate_cubic a M _ _ hd hc g _)) hw
  have hu : units χ (acted g w) = units χ w := same_unit a M χ g.2 w
  rw [moment,moment,acted_locations,hu,ht]
  exact mul_left_comm ..

theorem acted_value (hc : u.seed.Cubic) (g : Group3) (w : Family) :
    value a M φ W χ (φ (u.norm M)) w =
      factor J g.2 w * value a M φ W χ (φ (u.norm M)) (acted g w) := by
  have he : Function.Injective (locations (acted g w)) ↔ Function.Injective (locations w) := by
    rw [acted_locations]
    exact ⟨fun h i j hij => h (congrArg (point g.1) hij),
      fun h => (point g.1).injective.comp h⟩
  by_cases hw : Function.Injective (locations w)
  · rw [value,value,ite_eq_left hw,ite_eq_left (he.mpr hw),u.acted_moment M hc g w hw,
      map_mul,factor_map]
    exact mul_left_comm (φ (u.norm M)^w.1) _ _
  rw [value,value,ite_eq_right hw,ite_eq_right (he.not.mpr hw),mul_zero]

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
