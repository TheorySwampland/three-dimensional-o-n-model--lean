module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A pair of regular tests carrying the two-dimensional signed action,
with the magnetic coefficient fixed to one. -/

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

open Meet.Restart.Layer (supported_regular)

theorem read_turn (g : Signed (Fin 2)) (i : Fin 2) (x : regular v.fixed) :
    read v (g.perm i) (U (1,g) x) = g.sign i * read v i x := by
  have hm : action v.system v.orthogonal (1,g) (Y i) = g.sign i • Y (g.perm i) :=
    Speed.Depth.Radial.Magnetic.Spin.action_magnet
      (Speed.Depth.Radial.Magnetic.Spin.Source.ofModel v) g i
  have hs := (Response.read_turned (v.system.geometry.eigen (g.perm i)) (1,g)).read_sum x
  have ht := ((Band.read_controlled v (v.system.geometry.eigen i)).read_sum x).mul_left (g.sign i)
  refine hs.unique (ht.congr_fun fun n => ?_)
  obtain ⟨f,hx⟩ := v.representative (piece x n) (piece_local x n)
  rw [LinearMap.comp_apply,Band.read_cylinder v _ (Low.onTest v hx (1,g)),Low.rotated,
    Band.read_cylinder v _ hx]
  have he := (action v.system v.orthogonal (1,g)).inner_map_map ((v.cylinder f).read v.system) (Y i)
  rw [hm,real_inner_smul_right] at he
  rw [← he,mul_left_comm,← mul_assoc (g.sign i),← sq,g.sign_sq,one_mul]

private theorem first (hi : Band.Inner v 3) (hd : Δ ≤ 3) :
    ∃ x : regular v.fixed, read v 0 x = 1 := by
  have hM : Y 0 ∈ cut Q Δ 3 := band_mono hd (v.system.geometry.eigen 0).band
  obtain ⟨n,f,hf⟩ := hi (Y 0) hM
  have he := (cut Q Δ 3).inner_left_of_mem_orthogonal hM hf
  have hm : ⟪Y 0,Y 0⟫ = 1 := by
    simpa using orthonormal_iff_ite.mp v.system.geometry.orthonormal 0 0
  rw [inner_sub_left,hm,sub_eq_zero] at he
  let t : regular v.fixed :=
    ⟨_,supported_regular v.fixed (N := n+1)
      ((Orbit.source v.fixed).localize_expand (T := box n) (Finset.Subset.refl _) f)⟩
  refine ⟨((Model.ball n).val^Δ)⁻¹ • t,?_⟩
  rw [map_smul,read,Band.read_cylinder v _ (x := t) (f := f) rfl,he,mul_one,smul_eq_mul]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (Model.ball n).property _).ne'

def reflect : Group3 := (1,⟨1,fun i => decide (i = 0)⟩)

def exchange : Group3 := (1,⟨Equiv.swap 0 1,fun _ => false⟩)

structure Seed where
  test : Fin 2 → regular v.fixed
  unit : read v 0 (test 0) = 1
  odd : U halfTurn (test 0) = -test 0
  negative : U reflect (test 0) = -test 0
  second : U exchange (test 0) = test 1

theorem seed (hi : Band.Inner v 3) (hd : Δ ≤ 3) : Nonempty (Seed v) := by
  obtain ⟨x,hx⟩ := first v hi hd
  let y := (1/2:ℝ) • (x - U reflect x)
  let z := (1/2:ℝ) • (y - U halfTurn y)
  have hy : U reflect y = -y := by
    have he : reflect * reflect = 1 := Prod.ext rfl (Signed.ext rfl (fun _ => Bool.xor_self _))
    rw [show y = _ from (rfl : y = (1/2:ℝ) • (x - U reflect x)),map_smul,
      map_sub,← v.U.onTest_mul,he,v.U.onTest_one,← neg_sub,smul_neg]
  refine ⟨⟨![z,U exchange z],?_,?_,?_,rfl⟩⟩
  · have h₁ : read v 0 (U reflect x) = -read v 0 x := by
      simpa [reflect,Signed.sign] using read_turn v reflect.2 0 x
    have h₂ : read v 0 (U halfTurn y) = -read v 0 y := by
      simpa [halfTurn,Signed.sign] using read_turn v halfTurn.2 0 y
    change read v 0 z = _
    rw [show z = _ from (rfl : z = (1/2:ℝ) • (y - U halfTurn y)),map_smul,map_sub,h₂,
      show y = _ from (rfl : y = (1/2:ℝ) • (x - U reflect x)),map_smul,map_sub,h₁,hx]
    norm_num
  · change U halfTurn z = -z
    dsimp only [z]
    rw [map_smul,map_sub,← v.U.onTest_mul,show halfTurn * halfTurn = 1 from rfl,
      v.U.onTest_one,← neg_sub,smul_neg]
  · change U reflect z = -z
    dsimp only [z]
    rw [map_smul,map_sub,← v.U.onTest_mul,
      ← Speed.Depth.Radial.Magnetic.Spin.half_commutes reflect,
      v.U.onTest_mul,hy,map_neg,neg_sub_neg,← neg_sub,smul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
