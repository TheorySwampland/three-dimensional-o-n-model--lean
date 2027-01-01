module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer wall for one prediction is exactly the local wall at the next mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Critical Reference MeasureTheory NonGaussian Network Finset WordJet PowerSeries
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Eliminate (low)
open Network.Diagram (Branch Chain)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed)
open Layout (cover core point sensor physical)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q r η ξ V : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {F : Flow.Frame κ} {t : F.Tone} {k j : ℕ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {i : Chain (Contact.form t)} {n : ℕ}
namespace Sheet
open Diagram (Leg)
open Diagram.Forest (children subtree roots)
open Entry (group)
variable (d : Sheet A u t j k r V η ξ)
    {v : Branch (Contact.form t)} {p : Option (Branch (Contact.form t))}
local notation "S₀" => box (Survey.extentBox d.m j)
local notation "c₀" => Contact.fill b t d.p
local notation "b₀" => u.growth V
local notation "s₀" => steps u.l F.protect F.ratio.val (scene t)
local notation "r₀" => Tree.exitAt d.R d.T d.B (scene t)
local notation "y₀" => Tree.anchor d.T (scene t)
local notation "z₀" => Target.origin d.T d.B (scene t)
local notation "F₀" => Cut.Scheme.branch (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)
local notation "E₀" => below u.l F.protect F.ratio.val (scene t)
local notation "t₀" => Entry.terminal d.m d.N d.R d.ρ b t j
local notation "Z₀" => Layout.band t j
local notation "D₀" => Cut.Lattice.wall d.R d.T d.B (scene t) i
local notation "m₀" => physical d.T d.B t i
local notation "E₁" => spent u.l F.protect F.ratio.val (scene t) i
local notation "P₁" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i
local notation "U₁" => cover d.m d.N d.R t j i

include d

theorem scale_eq (i : Chain (Contact.form t)) (n : ℕ) :
    Cut.Lattice.wall d.R d.T d.B (scene t) i (n+1) =
      d.B * Cut.Lattice.wall d.R d.T d.B (scene t) i n := by
  rw [Cut.Lattice.wall,Cut.Lattice.wall,pow_succ',mul_assoc]

set_option maxHeartbeats 2200000 in
theorem move (hn : n < (Contact.form t).2.2 i) (x : PricePair) (h : d.Prefix i n x) :
    ∃ z, d.Prefix i (n+1) z ∧ Next a.q u.G u.ε ξ x z := by
  obtain ⟨hn₀,f,hf,rfl⟩ := h
  have hn' := Nat.succ_lt_succ hn
  have ha := d.context.schedule.advance d.context.protection d.context.ratio
    (Nat.lt_succ_self n) hn'
  have he := hf.mono (coe_subset.mpr ha) le_rfl le_rfl
  have hx := d.advance hn' (d.context.previous hn') he
  have hh : D₀ n ≤ D₀ (n+1) := by
    rw [d.scale_eq]
    exact Nat.le_mul_of_pos_left _ d.scale
  have hs := d.later hn' (d.context.previous hn') (d.radius i n) hh
    (d.context.mark_housed d.P d.axis.fits d.axis.ratio d.mesh hn₀)
    (d.context.mark_remote d.P d.axis.fits d.axis.ratio d.mesh hn') he
  refine ⟨_,⟨hn',_,hx,rfl⟩,?_⟩
  simpa only [d.scale_eq i n] using hs

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
