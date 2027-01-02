module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Place
import Mathlib.Tactic.Linarith

/-! Separate the predicted reference from the common central ring in the same working cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open scoped Classical

variable {A : Type} [Fintype A] {m c j d R N B k : ℕ} {z p : Site}
    {K : Channel (width m) A} {r δ η : ℝ}
    (h : Placed m N (c*j) R z) (a : Outward.Place m c j d p)

local notation "S₀" => domain m (c*j)
local notation "n₀" => 2*c*j
local notation "D" => (TreeJet.Layout.outer m ((c*j)^N) R z : Set Site)
local notation "E" => (TreeJet.Layout.outer m (2*c*j) (d/16) p : Set Site)

include h a in
theorem apart (hh : ‖p-z‖ = (d:ℝ)) (hr : R ≤ d) :
    Disjoint E D := by
  refine Set.disjoint_left.mpr fun u hu hv => ?_
  have he := a.wide.fits.limit hu
  have ht := h.room.limit hv
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (a.initial.first.positive.trans a.depth)
  have hb : 16*((d/16:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d 16
  have hx := norm_add_le (p-u) (u-z)
  rw [sub_add_sub_cancel,norm_sub_rev p u] at hx
  linarith only [he,ht,hh,hd,hb,hx,Nat.cast_le (α := ℝ) |>.mpr hr]

variable (hc : Meet.Mixing.Interior K)

def inner : Entry.Bundle K (2*c*j) ((2*c*j)*Entry.cost N (2*c*j)) D (h.sample hc) := by
  have ht : c*j ≤ 2*c*j := by rw [mul_assoc]; omega
  refine promote (h.sensor hc).bundle ht ?_
  have hp := h.positive.trans ht
  exact (Nat.pow_le_pow_left ht _).trans (Nat.le_mul_of_pos_left _ hp)

def exterior : Entry.Bundle K (2*c*j) ((2*c*j)*Entry.cost N (2*c*j)) E
    (Entry.sample K _ (a.single hc).within) := by
  have ht := a.wide.first.positive
  exact promote (a.single hc).bundle le_rfl
    ((cost_mono ht le_rfl h.exponent).trans (Nat.le_mul_of_pos_left _ ht))

variable [Nonempty A] {Q : Model (↥(domain m (c*j)) → A)}

theorem paired_leg (hB : TreeJet.Layout.budget m N ≤ B)
    (hs : StableLaw K B n₀ k r δ η Q) (hd : Disjoint E D) :
    Q.Faithful ((Entry.sample K _ (a.single hc).within).join (h.sample hc)) k r δ η :=
  join hB a.wide.large hs (exterior h a hc) (inner h hc) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
