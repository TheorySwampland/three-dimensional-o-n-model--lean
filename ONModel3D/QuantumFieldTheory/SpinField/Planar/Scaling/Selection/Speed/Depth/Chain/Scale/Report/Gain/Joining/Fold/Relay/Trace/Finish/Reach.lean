module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Every arm report before the chosen cut fits inside the larger physical shell, including the initial revealed cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center width_pos)
open Recovery.Letter (Sensor Word)
open TreeJet (Kernel Model Transferable StableLaw Passage)
open Relay.Layout (Placed Plan domain wall height level)
open Real (exp)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A : Type} [Fintype A] [MeasurableSpace A] {m N j k L d B n i D n₀ : ℕ}
    {p : Site} {K : Channel (width m) A} {Q : Model (↥(domain m j) → A)}
    {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {σ α M H δ η γ θ u v c e z : ℝ} {R ρ τ b r : Spacing}
    {X : (↥(domain m j) → A) → Direction}

local notation "W" => width L*d
local notation "U" => (TreeJet.Layout.outer m (j^N) d p : Set Site)
local notation "I" => (TreeJet.Layout.inner m (j^N) d p : Set Site)

variable [Nonempty A] (h : Plan m N j B n p R ρ τ b r)
local notation "Y" => h.panel hc P
local notation "a" => height R (Layout.level b r i)

omit [Nonempty A] [Fintype A] [MeasurableSpace A] in
include h in
theorem bounds (hd : 6*(Layout.level b r i).val ≤ d) :
    4*a ≤ d ∧ wall L B R r i ≤ width L*d := by
  have ht : R.val*(Layout.level b r i).val ≤ (Layout.level b r i).val :=
    mul_le_of_le_one_left (Layout.level b r i).property.le (by linarith only [h.start.small])
  have hu := (Layout.level b r i).property
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Layout.height_le R (Layout.level b r i),ht,hu,hd]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (Layout.wall_le h.ratio L R r i).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht,hu,hd]) (Nat.cast_nonneg _))

omit [MeasurableSpace A] in
theorem reach (hi : i ≤ n) (g : Placed m N j d p) (ha : 4*a ≤ d)
    (hD : TreeJet.Layout.budget m N ≤ D)
    (ht : Transferable K D j k α δ η Q) :
    (Y i).region ⊆ I ∧ Passage Q k α δ η U (g.sample hc) (Y i).kernel := by
  refine ⟨(h.before hc P hi).trans (Finset.coe_subset.mpr
    (Layout.nested.trans ((h.zone i hi).placed.hidden g ha))),?_⟩
  cases i with
  | zero =>
    have hd := (h.zone 0 hi).inserted
    exact g.first_passage (by omega) hc hD ht
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi)]
    exact (h.zone _ (Nat.le_of_succ_le hi)).placed.transition g hc
      ((h.expand i).trans (by omega)) hD ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
