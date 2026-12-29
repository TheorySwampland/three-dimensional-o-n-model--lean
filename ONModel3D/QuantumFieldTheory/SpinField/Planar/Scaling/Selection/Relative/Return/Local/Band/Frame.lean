module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection

/-! Each finite band has normalized right columns at every specified
energy. The projection aligns the dual family with those same columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

structure Frame (s : Setup v r) (T d : ℝ) where
  column : EnergyIndex v T d → Series (Fin r) (regular v.fixed)
  increment : Matrix (EnergyIndex v T d) (EnergyIndex v T d) (MvPowerSeries (Fin r) ℝ)
  base : ∀ i, atEnergy d v (term 0 (column i)) = term 0 (column i)
  normal : ∀ i j, evaluate (Letter.Packet.row (energyReadings (d := d) v T) i)
    (column j) = if i = j then 1 else 0
  zero : ∀ i j, constantCoeff (increment i j) = 0
  motion : ∀ j, rescale s d (column j) = column j + ∑ i, increment i j • column i

theorem frame (s : Setup v r) (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T) :
    Nonempty (Frame s T d) := by
  obtain ⟨U,G,h⟩ := energy_split v hT hd ho hi (absolute v hT)
  obtain ⟨V,L,hV,hN,hL,hm⟩ := lift_level h (start s d)
  refine ⟨⟨V,L,?_,hN,hL,hm⟩⟩
  intro i
  rw [hV,h.fixed]

structure Rows (z : Frame s T d) where
  row : I → Test →ₗ[R] R
  base : ∀ i x, constantCoeff (row i x) = energyReadings v T (term 0 x) i
  exact_column : ∀ i j, row i (z.column j) = if i = j then 1 else 0
  motion : ∀ i x, row i (rescale s d x) = row i x + ∑ k, z.increment i k * row k x

namespace Rows

variable {z : Frame s T d} (p : Rows z)

def operator : Module.End R Test := ∑ i, (p.row i).smulRight (z.column i)

theorem apply (x) : p.operator x = ∑ i, p.row i x • z.column i := by
  rw [operator,LinearMap.sum_apply]
  rfl

theorem column (i : I) : p.operator (z.column i) = z.column i := by
  rw [apply]
  exact Local.pin p.exact_column i

theorem idem (x) : p.operator (p.operator x) = p.operator x := by
  rw [apply p x,map_sum]
  simp only [map_smul,p.column]

theorem commute (x) : p.operator (rescale s d x) = rescale s d (p.operator x) := by
  rw [apply,apply]
  exact Local.move p.motion z.motion x

end Rows
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
