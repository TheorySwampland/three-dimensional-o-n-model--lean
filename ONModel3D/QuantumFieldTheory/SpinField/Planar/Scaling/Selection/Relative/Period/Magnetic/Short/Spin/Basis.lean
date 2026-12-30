module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Seed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The symmetries of the two tests determine their full low
coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Stress Meet.Reading Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Annulus.Symmetry (action halfTurn)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Eigen flow_symm UnitRadius band_mono)
open Stress.Fusion.Odd (Full)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Selection.Return.Local
open Band (EnergyIndex modeVector modeDegree modeFrame energyReadings cut)
open LocalTest (regular)
open Finset
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ α e : ℝ} {m : ℕ} (v : Model Q Δ m A)

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)
local notation "U" => v.U.onTest v.fixed
local notation "Y" => Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ

variable {v} (p : Seed v)

theorem Seed.odd_test (k : Fin 2) : U halfTurn (p.test k) = -p.test k := by
  fin_cases k
  · exact p.odd
  change U halfTurn (p.test 1) = -p.test 1
  rw [← p.second,← v.U.onTest_mul,Speed.Depth.Radial.Magnetic.Spin.half_commutes,
    v.U.onTest_mul,p.odd,map_neg]

theorem Seed.positive : U reflect (p.test 1) = p.test 1 := by
  have he : reflect * exchange = exchange * (halfTurn * reflect) := by
    refine Prod.ext rfl (Signed.ext rfl ?_)
    intro i
    fin_cases i <;> rfl
  rw [← p.second,← v.U.onTest_mul,he,v.U.onTest_mul,v.U.onTest_mul,p.negative,map_neg,p.odd,neg_neg]

theorem Seed.first : U exchange (p.test 1) = p.test 0 := by
  have he : exchange * exchange = 1 := by
    refine Prod.ext rfl (Signed.ext ?_ (fun _ => rfl))
    change Equiv.swap (0:Fin 2) 1 * Equiv.swap 0 1 = 1
    exact Equiv.Perm.ext fun _ => Equiv.swap_apply_self _ _ _
  rw [← p.second,← v.U.onTest_mul,he,v.U.onTest_one]

theorem Seed.components (k l : Fin 2) : read v k (p.test l) = if k = l then 1 else 0 := by
  have hz : read v 1 (p.test 0) = 0 := by
    have h : read v 1 (U reflect (p.test 0)) = read v 1 (p.test 0) := by
      simpa [reflect,Signed.sign] using read_turn v reflect.2 1 (p.test 0)
    rw [p.negative,map_neg] at h
    linarith only [h]
  have h₁ : read v 1 (U exchange (p.test 0)) = read v 0 (p.test 0) := by
    simpa [exchange,Signed.sign] using read_turn v exchange.2 0 (p.test 0)
  have h₀ : read v 0 (U exchange (p.test 0)) = read v 1 (p.test 0) := by
    simpa [exchange,Signed.sign] using read_turn v exchange.2 1 (p.test 0)
  rw [p.second,p.unit] at h₁
  rw [p.second,hz] at h₀
  fin_cases k <;> fin_cases l <;> simp [p.unit,hz,h₁,h₀]

theorem Seed.real (hf : Full K Δ) (k : Fin 2) (j : EnergyIndex v 3 Δ) :
    energyReadings v 3 (p.test k) j = pairing v k j.val := by
  have he := low v hf le_rfl le_rfl (p.test k) j
  simp only [p.odd_test,sub_neg_eq_add,map_add,Pi.add_apply,p.components,add_mul,
    ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
