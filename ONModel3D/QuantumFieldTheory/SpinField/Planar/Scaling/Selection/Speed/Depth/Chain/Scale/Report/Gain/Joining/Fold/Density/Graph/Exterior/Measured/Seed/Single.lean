module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Word
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A fixed template ring uses a mesh at twice the common depth. Its depth and cardinality still fit the original degree-one entry budget once the common depth exceeds a fixed threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Finset WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Density.Outward (Place)
open Lag.Endcap
open Lag.Endcap.Template (Leg Locations)
open Lag.Endcap.Locality (Packed)
open Relay.Layout (domain)
open Real (exp log)
open scoped Classical Topology

variable {κ A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m C k j s n d l q r : ℕ} {p : I → Site} {z c : Site}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {x : X} {H M ε : ℝ}

theorem tight (a : Place m C n d z) (hj : 384 * width m ≤ C*n) :
    (TreeJet.Layout.report m (2*C*n) (d/16) z).2.card ≤ Entry.cost 1 (C*n) := by
  have hh := a.wide.fits.size.2
  have hp : 1 ≤ 2*C*n := by have := a.large_box; omega
  rw [Survey.thickness,max_eq_right hp] at hh
  refine (TreeJet.Layout.ring_card ..).trans ?_
  change (2*TreeJet.Layout.reach m (2*C*n) (d/16)+1)^3 ≤ (C*n)^(5*3)
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have ht : 2*(12*width m*(2*C*n)^4) = (C*n)^4*(384*width m) := by ring
  rw [pow_succ (C*n) 4]
  exact (show 2*TreeJet.Layout.reach m (2*C*n) (d/16)+1 ≤ 2*(12*width m*(2*C*n)^4) by omega).trans
    (ht.trans_le (Nat.mul_le_mul_left _ hj))

theorem single (a : Place m C n d z) (hj : 384 * width m ≤ C*n)
    (hc : Meet.Mixing.Interior K) :
    Entry.Single K (C*n) (Entry.cost 1 (C*n)) (domain m (C*n))
      ↑(TreeJet.Layout.outer m (2*C*n) (d/16) z)
      (TreeJet.Layout.report m (2*C*n) (d/16) z) :=
  ⟨Locality.duration a,tight a hj,(a.single hc).within,(a.single hc).localize⟩

omit [Fintype I] in
theorem outside_arm (a : Locations m C n d l p) (hh : 0 < ‖c‖)
    (hl : 16*(l:ℝ) ≤ ‖c‖) (hr : 4*(r:ℝ) ≤ ‖c‖) (i : I) :
    (TreeJet.Layout.outer m (2*C*n) (d/16) (p i) : Set Site) ⊆
      (StatisticalMechanics.move c (box r) : Set Site)ᶜ := by
  intro x hx hx'
  have hu := (a.positioned i).wide.fits.limit hx
  have ht : 16*((d/16:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d 16
  have hv := (mem_move_box _ _ _).mp hx'
  have hg := norm_le_norm_sub_add c x
  rw [norm_sub_rev] at hg
  linarith only [hh,hl,hr,hu,ht,hv,hg,a.housed i,norm_le_norm_sub_add x (p i),
    Nat.cast_nonneg (α := ℝ) l]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
