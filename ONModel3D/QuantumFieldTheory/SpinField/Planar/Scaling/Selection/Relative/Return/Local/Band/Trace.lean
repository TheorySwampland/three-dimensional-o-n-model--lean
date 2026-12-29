module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Ordinary

/-! The real high-energy remainder of a finite-algebra read follows
the ordinary reverse path. Its forcing is the projected sum of the
retained coordinates and terms of strictly lower algebra order. -/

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

open Digit.Hole (digit)
open LocalTest (reverse)

def trace (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  Slice.read (a.eval M) M L (walk s u t x)

def source (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  ∑ c ∈ (Jet.box (Fin r) M).erase 0, s.dynamics.T s.dynamics.potential c
    (S (digit m t u) (trace a M (move L (a.eval M (monomial c 1))) u t x))

def retained (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  V.ordinary (trace a M L u t x)

def residual (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  trace a M L u t x - V.retained a M L u t x

def forcing (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  let y := reverse v.estimates (S (digit m t u) (V.retained a M L u t x)) +
    source a M L u t x
  y - V.ordinary y

theorem trace_step (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :
    trace a M L u (t+1) x = reverse v.estimates (S (digit m t u) (trace a M L u t x)) +
      source a M L u t x := by
  have h : move L (a.eval M (monomial 0 1)) = L := by
    apply LinearMap.ext
    intro c
    rw [move_apply,monomial_zero_one,map_one,one_mul]
  have he (c : Fin r →₀ ℕ) (y : regular v.fixed) :
      Shift.piece (posterior s) c y = s.dynamics.T s.dynamics.potential c y := by
    change term c (posterior s (embed y)) = _
    rw [posterior,lift_embed]
  rw [trace,Path.walk_succ,Slice.convolution (a.eval M) (a.eval_tail M),
    ← add_sum_erase _ _ (zero_in_window _ _),h]
  simp only [he,Slice.read_linear,(s.dynamics.posterior s.dynamics.potential
    s.dynamics.initial).approaches.start,source,trace]

theorem residual_kernel (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :
    readings v T (V.residual a M L u t x) = 0 ∧
    readings v T (V.forcing a M L u t x) = 0 :=
  ⟨V.ordinary_complement _,V.ordinary_complement _⟩

theorem residual_step (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :
    V.residual a M L u (t+1) x =
      reverse v.estimates (S (digit m t u) (V.residual a M L u t x)) +
        V.forcing a M L u t x := by
  let P := (reverse v.estimates).comp (S (digit m t u))
  let y := V.residual a M L u t x
  let r := V.retained a M L u t x
  let z := P r + source a M L u t x
  have he : trace a M L u (t+1) x = P y + z := by
    have h : trace a M L u t x = y + r := (sub_add_cancel ..).symm
    rw [trace_step,h]
    change P (y+r) + _ = _
    rw [map_add,add_assoc]
  have hz : V.ordinary (P y) = 0 :=
    V.ordinary_zero (V.reverse_kernel (V.shift_kernel a _ (V.residual_kernel a M L u t x).1))
  change trace a M L u (t+1) x - V.ordinary (trace a M L u (t+1) x) = P y + (z - V.ordinary z)
  rw [he,map_add,hz,zero_add,add_sub_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
