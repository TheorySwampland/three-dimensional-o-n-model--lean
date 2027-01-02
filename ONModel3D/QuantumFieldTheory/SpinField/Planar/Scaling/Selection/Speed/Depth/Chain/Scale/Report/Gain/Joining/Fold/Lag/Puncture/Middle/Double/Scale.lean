module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both centers use the same reserved annulus. One extra factor of the observation scale leaves strict separation at each end. -/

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

def reserve (σ W : ℝ) (a : Signal.Mark) := (reduced (σ+1) W a).2.1

theorem reserve_le (hw : 16 ≤ exp W) :
    16*(reserve σ W a:ℝ) ≤ a.2.1 * exp (-σ*W) := by
  have hh : (reserve σ W a:ℝ) ≤ a.2.1*exp (-(σ+1)*W) :=
    Nat.floor_le (by positivity)
  have ht := mul_le_mul hw hh (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [mul_left_comm (exp W),← Real.exp_add] at ht
  rwa [show W + -(σ+1)*W = -σ*W by ring] at ht

theorem room (hm : 1 < width m) (hC : 1 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ d, Relay.Positive.Range m j d →
      TreeJet.Layout.Room m ((C*j)^2) d := by
  have hb : 1 < b₀ := by exact_mod_cast hm
  have hg : 0 < 32*C^8 := Nat.mul_pos (by decide) (pow_pos hC _)
  filter_upwards [TreeJet.Layout.third_room 2 hb 1 (32*C^8),eventually_ge_atTop 1]
    with j ht hj d hd
  obtain ⟨u,hu,_,rfl⟩ := hd
  have h₀ := (TreeJet.Layout.third_fit hb (by decide : 0 < 1) hg (ht _ hu)).1
  refine ⟨hm,?_⟩
  rw [TreeJet.Layout.thickness_eq 2 hj] at h₀
  rw [TreeJet.Layout.thickness_eq 2 (one_le_mul_of_one_le_of_one_le hC hj),mul_pow]
  simpa only [mul_assoc] using h₀

theorem locations (h : Expense.Record K g j p) (i : Index p) (hC : 1 ≤ C)
    (hz : ‖z-(p.get i).1‖ = ((p.get i).2.1:ℝ))
    (ha : d ≤ (p.get i).2.1) (hr : TreeJet.Layout.Room m ((C*j)^2) d) :
    Placed m 2 (C*j) d (p.get i).1 ∧ Placed m 2 (C*j) d z := by
  refine ⟨Merge.inside h hC (by decide) i hr.fits ha,
    ⟨by decide,h.large.trans (Nat.le_mul_of_pos_left _ hC),hr,?_⟩⟩
  have hu : ‖(p.get i).1‖ ≤ (Survey.extentBox m j:ℝ) :=
    mem_box_norm.mp (h.parcel.inside (Survey.included K _ p i (by simp [Survey.support])))
  have ht := Nat.cast_le (α := ℝ) |>.mpr (Merge.capacity h hC)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
  have hh := Nat.cast_le (α := ℝ) |>.mpr (h.upper i)
  linarith only [hu,ht,hh,hz,norm_le_norm_sub_add z (p.get i).1,
    Nat.cast_le (α := ℝ) |>.mpr ha,Nat.cast_nonneg (α := ℝ) (p.get i).2.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
