module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Parity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Limit

/-! The low odd projection of a regular test in the radial eigenbasis. -/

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

def pairing (k : Fin 2) (j : Band.ModeIndex Q Δ 3) : ℝ := ⟪Y k,modeVector v 3 j⟫

theorem pairing_zero (k : Fin 2) (j : Band.ModeIndex Q Δ 3) (hne : modeDegree v 3 j ≠ Δ) :
    pairing v k j = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have h := flow_symm v.system.geometry.conformal v.system.geometry.bounded ht
    (Y k) (modeVector v 3 j)
  rw [v.system.geometry.eigen k (1/2) ht,(modeFrame v 3).law j (1/2) ht,
    real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left fun hd =>
    hne ((Real.rpow_right_inj ht.1 (by norm_num)).mp hd.symm)

theorem gram (hd : Δ ≤ 3) (k l : Fin 2) :
    ∑ j : EnergyIndex v 3 Δ, pairing v k j.val * pairing v l j.val =
      if k = l then 1 else 0 := by
  let b := (modeFrame v 3).basis
  let F (j : Band.ModeIndex Q Δ 3) := pairing v k j * pairing v l j
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => modeDegree v 3 i = Δ) F
  have hzero : (∑ i : {i : Band.ModeIndex Q Δ 3 // modeDegree v 3 i ≠ Δ}, F i.val) = 0 :=
    sum_eq_zero fun i _ => by simp only [F,pairing_zero v k i.val i.property,zero_mul]
  rw [hzero,add_zero] at hsplit
  have hs : (∑ i : EnergyIndex v 3 Δ, F i.val) = ∑ i, F i := by
    convert hsplit using 1
    congr 1
    ext t
    simp only [mem_univ]
  change (∑ i : EnergyIndex v 3 Δ, F i.val) = _
  rw [hs]
  let J : cut Q Δ 3 := ⟨Y k,band_mono hd (v.system.geometry.eigen k).band⟩
  let L : cut Q Δ 3 := ⟨Y l,band_mono hd (v.system.geometry.eigen l).band⟩
  calc
    ∑ i, F i = ∑ i, ⟪J,b i⟫ * ⟪b i,L⟫ := by
      refine sum_congr rfl fun i _ => ?_
      change ⟪Y k,modeVector v 3 i⟫ * ⟪Y l,modeVector v 3 i⟫ =
        ⟪Y k,modeVector v 3 i⟫ * ⟪modeVector v 3 i,Y l⟫
      rw [real_inner_comm (modeVector v 3 i) (Y l)]
    _ = ⟪J,L⟫ := b.sum_inner_mul_inner J L
    _ = _ := orthonormal_iff_ite.mp v.system.geometry.orthonormal k l

def read (i : Fin 2) := Band.read v (v.system.geometry.eigen i)

private theorem low_inner (hf : Full K Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ)
    (j : Band.ModeIndex Q Δ 3) (hj : modeDegree v 3 j ≤ α) (x : space Q Δ) :
    let z := x - action v.system v.orthogonal halfTurn x
    ⟪z,modeVector v 3 j⟫ = ∑ k, ⟪z,Y k⟫ * pairing v k j := by
  have hm₀ : Eigen G Δ (modeDegree v 3 j) (modeVector v 3 j) := (modeFrame v 3).law j
  have hm : modeVector v 3 j ∈ cut Q Δ Δ := hg (band_mono hj hm₀.band)
  have ho := (cut Q Δ Δ).inner_left_of_mem_orthogonal hm
    (v.system.geometry.orthogonal hf
      (Speed.Depth.Radial.Magnetic.Spin.difference v.system v.orthogonal x))
  rw [inner_sub_left,sub_eq_zero,Stress.Fusion.Odd.Magnet.projection,sum_inner] at ho
  refine ho.trans (sum_congr rfl fun k _ => ?_)
  exact real_inner_smul_left _ _ _

theorem low (hf : Full K Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ) (he : e ≤ α)
    (x : regular v.fixed) (j : EnergyIndex v 3 e) :
    energyReadings v 3 (x - U halfTurn x) j =
      ∑ k, read v k (x - U halfTurn x) * pairing v k j.val := by
  have hl (n : ℕ) :
      energyReadings v 3 (piece x n - U halfTurn (piece x n)) j =
        ∑ k, read v k (piece x n - U halfTurn (piece x n)) * pairing v k j.val := by
    obtain ⟨f,hx⟩ := v.representative (piece x n) (piece_local x n)
    change Band.readings v 3 _ j.val = _
    rw [map_sub,Pi.sub_apply,Band.readings_local v 3 hx,
      Band.readings_local v 3 (Low.onTest v hx halfTurn),Low.rotated,← mul_sub,
      ← inner_sub_left,low_inner v hf hg j.val (j.property.trans_le he),mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [read,map_sub,Band.read_cylinder v _ hx,
      Band.read_cylinder v _ (Low.onTest v hx halfTurn),Low.rotated,← mul_sub,
      ← inner_sub_left,mul_assoc]
    by_cases hd : modeDegree v 3 j.val = Δ
    · rw [hd]
    rw [pairing_zero v k _ hd,mul_zero,mul_zero,mul_zero]
  let R := Band.read v ((modeFrame v 3).law j.val)
  have hr := ((Band.read_controlled v ((modeFrame v 3).law j.val)).read_sum x).sub
    ((Response.read_turned ((modeFrame v 3).law j.val) halfTurn).read_sum x)
  have hs := hasSum_sum (s := (univ : Finset (Fin 2))) fun k _ =>
    (((Band.read_controlled v (v.system.geometry.eigen k)).read_sum x).sub
      ((Response.read_turned (v.system.geometry.eigen k) halfTurn).read_sum x)).mul_right
        (pairing v k j.val)
  change R _ = _
  simp only [map_sub,LinearMap.comp_apply,read] at hr hs ⊢
  exact hr.unique (hs.congr_fun fun n => by
    specialize hl n
    change R _ = _ at hl
    simp only [read,map_sub] at hl
    exact hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
