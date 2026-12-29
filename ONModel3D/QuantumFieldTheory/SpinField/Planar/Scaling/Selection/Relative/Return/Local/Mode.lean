module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Transfer

/-! Lift every eigenvector through energy three using one posterior.
The detector variables are fixed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

def posterior : Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  lift (s.dynamics.T s.dynamics.potential)

def rescale (d : ℝ) :
    Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  (C ((width m:ℝ)^d) : MvPowerSeries (Fin r) ℝ) • posterior s

theorem start (d : ℝ) (x : Series (Fin r) (regular v.fixed)) :
    term 0 (rescale s d x) = atEnergy d v (term 0 x) := by
  have h := (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start
  rw [rescale,LinearMap.smul_apply,term_C,posterior,lift_initial,h]
  rfl

structure Level (s : Setup v r) (he : Outer v) (d : ℝ) where
  column : EnergyIndex v d → Series (Fin r) (regular v.fixed)
  increment : Matrix (EnergyIndex v d) (EnergyIndex v d) (MvPowerSeries (Fin r) ℝ)
  base : ∀ i, atEnergy d v (term 0 (column i)) = term 0 (column i)
  normal : ∀ i j, evaluate (Letter.Packet.row (energyReadings (d := d) he) i) (column j) =
    if i = j then 1 else 0
  zero : ∀ i j, constantCoeff (increment i j) = 0
  motion : ∀ j, rescale s d (column j) = column j + ∑ i, increment i j • column i

theorem level (he : Outer v) (hi : Inner v) (hd : d ≤ 3) : Nonempty (Level s he d) := by
  obtain ⟨U,G,h⟩ := energy_split hd he hi (high_absolute v he)
  obtain ⟨V,L,hV,hN,hL,hm⟩ := Letter.Period.Mark.Shift.lift_level h (start s d)
  refine ⟨⟨V,L,?_,hN,hL,hm⟩⟩
  intro i
  rw [hV,h.fixed]

theorem all_levels (he : Outer v) (hi : Inner v) :
    Nonempty (∀ d : ℝ, d ≤ 3 → Level s he d) :=
  ⟨fun _ hd => (level s he hi hd).some⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
