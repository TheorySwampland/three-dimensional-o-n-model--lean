module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Beam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Relate the physical step to the restored magnetic factor. The common unit of every satellite cancels without extracting any root in the jet algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {h : Room F q η γ} (S : Sheet hn ψ h o y)
    (he : S.form = W.read M ((realForm n).val.comp ψ))
    {k j l : ℕ} {x : Cloud k} (c : Fin k → Fin 2) {Y : ℕ → Cloud k}
local notation "J" => Jet ℂ n
local notation "E" => Mass F q

open Letter.Period.Magnetic.Short (origin region snap)
open Letter.Period.Magnetic.Short.Spin (label)
open Selection.Return.Local.Smooth (kernel sites)

variable {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}
    (b : Beam h S.probes U g) {p : ℕ}

local notation "χ" => W.charge M


structure Weights (p : ℕ) : Prop where
  radix : F.ratio.val^p = (width m : ℝ)
  factor : b.factor = ((realForm n).val.comp ψ) (χ F.ratio.val)
  center : b.center = ((realForm n).val.comp ψ) (χ F.ends.unit.val⁻¹)

variable {b W S} (e : Weights W S b p)

include e

theorem Weights.power :
    b.factor^p = ((realForm n).val.comp ψ) (a.eval M (W.ratio⁻¹)) := by
  have hr : χ (width m : ℝ) * a.eval M W.ratio = 1 := by
    rw [← W.charge_radix M,mul_comm,W.charge_inv M _ (one_pos.trans (Smooth.base_one v))]
  have hh := W.ratio_pos.ne'
  have he : a.eval M W.ratio * a.eval M (W.ratio⁻¹) = 1 := by
    rw [mul_comm,← map_mul,MvPowerSeries.inv_mul_cancel _ hh,map_one]
  rw [e.factor,← map_pow,← W.charge_pow M _ F.ratio.property,e.radix]
  exact congrArg ((realForm n).val.comp ψ) (by
    calc
      χ (width m : ℝ) = χ (width m : ℝ) * (a.eval M W.ratio * a.eval M (W.ratio⁻¹)) := by
        rw [he,mul_one]
      _ = _ := by rw [← mul_assoc,hr,one_mul])

theorem Weights.gain (j : ℕ) :
    b.gain j * ((realForm n).val.comp ψ) (χ (orbitUnit F j).val) = b.amplitude := by
  have hd : χ F.ratio.val ^ j * χ (Slot.scale F j).val = 1 := by
    rw [Slot.scale_val,← W.charge_pow M _ F.ratio.property,mul_comm,
      W.charge_inv M _ (pow_pos F.ratio.property j)]
  have ha : χ F.ends.unit.val⁻¹ * χ F.ends.unit.val = 1 :=
    W.charge_inv M _ F.ends.unit.property
  have he : (orbitUnit F j).val = (Slot.scale F j).val * F.ends.unit.val := rfl
  rw [Beam.gain,e.factor,e.center,he,W.charge_mul M _ (Slot.scale F j).property _
    F.ends.unit.property,← map_pow,map_mul]
  calc
    _ = b.amplitude * (((realForm n).val.comp ψ) (χ F.ratio.val ^ j * χ (Slot.scale F j).val) *
          ((realForm n).val.comp ψ) (χ F.ends.unit.val⁻¹ * χ F.ends.unit.val)) := by
      simp only [map_mul]
      ac_rfl
    _ = _ := by rw [hd,ha,map_one,mul_one,mul_one]

theorem Weights.unit (hs : (b.amplitude * (((realForm n).val.comp ψ) (W.norm M)))^2 = 1) (j : ℕ) : IsUnit (b.gain j) := by
  refine IsUnit.of_mul_eq_one (((realForm n).val.comp ψ) (χ (orbitUnit F j).val) * (((realForm n).val.comp ψ) (W.norm M)) * (b.amplitude * (((realForm n).val.comp ψ) (W.norm M)))) ?_
  rw [← mul_assoc,← mul_assoc (b.gain j),e.gain,← pow_two,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
