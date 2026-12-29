module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin

/-! The ordinary complement of all band coordinates is invariant
under every lattice translation. Lift a vector by the formal high
projection before taking its constant coefficient. -/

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

open LocalTest (reverse)

def ordinary : Module.End ℝ (regular v.fixed) := Letter.Period.Mark.Shift.piece V.low 0

theorem low_initial (x : Test) :
    term 0 (V.low x) = V.ordinary (term 0 x) := by
  rw [Letter.Period.Mark.Shift.expansion,Finsupp.antidiagonal_zero,sum_singleton]
  rfl

theorem ordinary_apply (x : regular v.fixed) :
    V.ordinary x = ∑ e ∈ levels v T, ∑ i : EnergyIndex v T e,
      energyReadings v T x i • term 0 ((V.layer e).column i) := by
  change term 0 (V.low (embed x)) = _
  simp only [low_apply,map_sum,term_smul,Finsupp.antidiagonal_zero,sum_singleton,
    coeff_zero_eq_constantCoeff_apply,Rows.base,initial]

theorem ordinary_zero {x : regular v.fixed} (hx : readings v T x = 0) :
    V.ordinary x = 0 := by
  rw [ordinary_apply]
  refine sum_eq_zero fun e _ => sum_eq_zero fun i _ => ?_
  have h : energyReadings v T x i = 0 := congrFun hx i.val
  rw [h]
  exact zero_smul ℝ (term 0 ((V.layer e).column i))

theorem ordinary_complement (x : regular v.fixed) :
    readings v T (x - V.ordinary x) = 0 := by
  have h := V.high_base (embed x)
  rwa [high_apply,map_sub,low_initial,initial] at h

theorem above_initial {x : Test} (h : V.Above a M (T+1) x) :
    readings v T (term 0 x) = 0 := by
  funext i
  let e := modeDegree v T i
  let j : EnergyIndex v T e := ⟨i,rfl⟩
  have hd : e < T+1 := ((modeDegree_range v T i).2).trans_lt (lt_add_one _)
  have he := congrArg (UniqueCFT.Rigidity.Arc.QuotientRing.residue
    a.drift M a.experiment.zero) (h e hd j)
  rw [entry,Pair.residue_eval,Rows.base,map_zero] at he
  exact he

include V a in
theorem shift_kernel (u : Site) {x : regular v.fixed} (hx : readings v T x = 0) :
    readings v T (S u x) = 0 := by
  have h := (V.above_high a 0 (T+1) (embed x)).shift u
  have hy := V.above_initial a 0 h
  rwa [term_linear,high_apply,map_sub,low_initial,initial,V.ordinary_zero hx,sub_zero] at hy

include V in
theorem reverse_kernel {x : regular v.fixed} (hx : readings v T x = 0) :
    readings v T (reverse v.estimates x) = 0 := by
  funext i
  rw [readings_predict v V.cutoff V.outside,hx,Pi.zero_apply,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
