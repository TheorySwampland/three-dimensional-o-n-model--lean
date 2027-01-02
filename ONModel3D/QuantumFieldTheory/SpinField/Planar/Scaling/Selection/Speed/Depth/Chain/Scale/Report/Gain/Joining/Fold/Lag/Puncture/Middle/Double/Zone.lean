module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two terminal observation regions are disjoint and separated from the protected zone, for either orientation of the second point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index thickness)
open Relay.Layout (Placed domain)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j C r d : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {z c : Site}
    {i : Index p}
local notation "J₀" => C*j
local notation "b₀" => (width m:ℝ)
local notation "A₀" => reduced (σ+1) W a
local notation "D₀" => Prod.fst (Prod.snd A₀)
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)

variable {y : Site} {J : ℕ}
local notation "U₁" => (Layout.outer m (J^2) d z : Set Site)
local notation "U₂" => (Layout.outer m (J^2) d y : Set Site)

theorem apart (h : Placed m 2 J d z) (hd : (d:ℝ) < ‖z-y‖) :
    Disjoint U₁ U₂ := by
  refine Set.disjoint_left.mpr fun t ht hs => ?_
  have hu := norm_sub_le_norm_sub_add_norm_sub y t z
  rw [norm_sub_rev y t,norm_sub_rev y z] at hu
  linarith only [h.room.limit ht,h.room.limit hs,hd,hu]

theorem outside (h : Placed m 2 J d z) (hd : 16*(d:ℝ) ≤ ‖c-z‖)
    (hr : 4*(r:ℝ) ≤ ‖c-z‖) :
    Disjoint U₁ zone₀ := by
  refine Set.disjoint_left.mpr fun t ht hs => ?_
  have hu := norm_sub_le_norm_sub_add_norm_sub c t z
  rw [norm_sub_rev c t] at hu
  have h₁ : ‖t-c‖ ≤ r := (mem_move_box ..).mp hs
  have h₂ : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
    (Nat.mul_pos (by decide : 0 < 32) (Layout.Room.positive _)) |>.trans_le h.room.fits)
  linarith only [h.room.limit ht,hu,h₁,h₂,hd,hr]

theorem bundle (hc : Meet.Mixing.Interior K) (h : Placed m 2 J d z) (h' : Placed m 2 J d y)
    (hp : Disjoint U₁ U₂) (hx : Disjoint (U₁ ∪ U₂) zone₀) :
    Nonempty (Entry.Bundle K J (2*Entry.cost 2 J) zone₀ᶜ
      ((h.sample hc).join (h'.sample hc))) := by
  have hh := (h.sensor hc).bundle.join (h'.sensor hc).bundle hp
  exact ⟨hh.mono (fun _ hu hv => Set.disjoint_left.mp hx hu hv) (two_mul _).ge⟩

theorem protection (hσ : 0 < σ) (hW : 0 ≤ W) (hw : 16 ≤ exp W)
    (h : Placed m 2 J (reserve σ W a) a.1)
    (hz : ‖z-a.1‖ = (a.2.1:ℝ))
    (h₀ : (a.2.1:ℝ)*exp (-σ*W) ≤ ‖c-a.1‖)
    (h₁ : (a.2.1:ℝ)*exp (-σ*W) ≤ ‖c-z‖)
    (hr₀ : 4*(r:ℝ) ≤ ‖c-a.1‖) (hr₁ : 4*(r:ℝ) ≤ ‖c-z‖)
    (h' : Placed m 2 J (reserve σ W a) z) :
    let D := reserve σ W a
    let U := (Layout.outer m (J^2) D z : Set Site)
    let V := (Layout.outer m (J^2) D a.1 : Set Site)
    Disjoint U V ∧ Disjoint (U ∪ V) zone₀ := by
  have he := reserve_le (a := a) (σ := σ) hw
  have hd : 0 < (reserve σ W a:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
    (Nat.mul_pos (by decide : 0 < 32) (Layout.Room.positive _)) |>.trans_le h.room.fits)
  have hu := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) a.2.1)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) hW))
  exact ⟨apart h' (by linarith only [hd,he,hz,hu]),Set.disjoint_union_left.mpr
    ⟨outside h' (he.trans h₁) hr₁,outside h (he.trans h₀) hr₀⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
