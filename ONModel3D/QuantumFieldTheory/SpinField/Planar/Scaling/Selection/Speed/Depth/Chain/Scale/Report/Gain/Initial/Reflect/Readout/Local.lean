module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Actual

/-! Translate a letter observation and its free charge without changing the wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference
open Critical Stress.Fixed Carrier
open Carrier.Spin (cellValue)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width tile center)

open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ} {ℓ : ℕ}
    {P : Sensor A 0 ℓ} {ν : ProbabilityMeasure Ω} {p : Letters A} {κ δ : ℝ}

open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (Repeated)

local notation "moveBox" => StatisticalMechanics.move

variable {z : Site} {r t : ℕ}

theorem Reads.localize (hf : Reads (moveBox z (box r)) f) (P : Sensor A 0 ℓ)
    (ht : combine r ℓ ≤ t) :
    Wall.Local (width ℓ • z) t (cellValue P f) := by
  have h : Wall.Local (Stress.Fixed.Construction.Mesh.Root.Block.center 0 ℓ z) (combine r ℓ) (cellValue P f) :=
    ⟨hf.value_bounded P,fun σ => (hf.value_unit P σ).1,
      hf.value_support P (fun _ hi => coe_subset.mpr (Clump.tile_region (l := ℓ) hi))⟩
  simpa only [Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add] using h.extend ht

theorem Reads.outside (hf : Reads V f) (P : Sensor A 0 ℓ)
    (ht : ∀ i ∈ V, Disjoint (tile 0 ℓ i) (moveBox z (box t))) :
    Wall.Outside z t (cellValue P f) :=
  hf.value_support P fun i hi _ hx he => Finset.disjoint_left.mp (ht i hi) hx he

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Reads.shift (hf : Reads V f) (z : Site) :
    Reads (moveBox z V) (f ∘ Reference.shift z) :=
  ⟨fun _ _ e => hf.support fun i hi => e (z+i) ((StatisticalMechanics.mem_move z i).mpr hi),
    fun _ => hf.pos _,fun _ => hf.unit _⟩

theorem Reads.value_shift (hf : Reads (box r) f) (hP : Repeated ℓ P.read) (z : Site) :
    cellValue P (f ∘ Reference.shift z) = cellValue P f ∘ θ (width ℓ • z) :=
  funext fun σ => Spin.cell_shift hP hf.support z σ

theorem Reads.charge_shift (hf : Reads (box r) f) (hP : Repeated ℓ P.read) (z : Site) (t : ℕ) :
    Wall.cost (width ℓ • z) t (cellValue P (f ∘ Reference.shift z)) =
      Wall.cost 0 t (cellValue P f) := by
  rw [hf.value_shift hP,Wall.cost_shift (hf.value_bounded P),Wall.cost]
  have he : moveBox 0 (box (4*t)) = box (4*t) := by ext; simp
  rw [he]
  rfl

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
