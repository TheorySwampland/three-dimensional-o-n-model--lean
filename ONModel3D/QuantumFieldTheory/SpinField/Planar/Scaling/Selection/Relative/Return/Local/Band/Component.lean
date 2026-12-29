module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size

/-! Pull a moving energy reading onto the finite family of real
coefficient tests. The only term with no reduction of the stationary
order is the ordinary radial coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum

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

open Finset
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open UniqueCFT.Rigidity.Arc (QuotientRing)

variable (V : Spectrum s T)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Priced Growth amount walk Ready)
open Letter.Period.Local.Control (Bound size_smul size_mono)
open Letter.Period.Mark
open Letter.Period.Mark.Slice (Order move move_apply order_move order_zero order_top)
open UniqueCFT.Rigidity.Arc (Jet)
open Meet.Reading.Orbit.Moment (size size_nonneg)

theorem entry_sum (i : I) (L : Dual ℝ B) (x : Test) :
    L (V.entry a M i x) =
      ∑ c ∈ Jet.box (Fin r) M, (V.dual d).coefficient i c
        (Slice.read (a.eval M) M (move L (a.eval M (monomial c 1))) x) := by
  rw [entry,(V.dual d).evaluated a M,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Slice.dual (a.eval M) (a.eval_tail M),move_apply]

theorem zero_in_window (ι : Type) [Fintype ι] (N : ℕ) :
    (0 : ι →₀ ℕ) ∈ Jet.box ι N := mem_Iic.mpr bot_le

theorem entry_head (i : I) (L : Dual ℝ B) (x : Test) :
    L (V.entry a M i x) =
      energyReadings v T (Slice.read (a.eval M) M L x) i +
      ∑ c ∈ (Jet.box (Fin r) M).erase 0, (V.dual d).coefficient i c
        (Slice.read (a.eval M) M (move L (a.eval M (monomial c 1))) x) := by
  have hzero : (0 : Fin r →₀ ℕ) ∈ Jet.box (Fin r) M := zero_in_window _ _
  have h : move L (a.eval M (monomial 0 1)) = L := by
    apply LinearMap.ext
    intro c
    rw [move_apply,monomial_zero_one,map_one,one_mul]
  rw [entry_sum,← add_sum_erase _ _ hzero,h,(V.dual d).coefficient_zero]

theorem lower_order {j : ℕ} {L : Dual ℝ B} (hl : Order (a.eval M) (j+1) L)
    {c : Fin r →₀ ℕ} (hc : c ≠ 0) :
    Order (a.eval M) j (move L (a.eval M (monomial c 1))) := by
  apply order_move (a.eval M) hl
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_monomial_ne (Ne.symm hc)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
