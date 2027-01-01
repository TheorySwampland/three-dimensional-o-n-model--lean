module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Start the transfer chain with the exact product of the children's terminal jets. -/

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

def Prefix (i : Chain (Contact.form t)) (n : ℕ) (x : PricePair) :=
  ∃ hn : n < (Contact.form t).2.2 i + 1, ∃ f : Entry.Output A (Layout.wall d.m d.N d.R t j i n) → Direction,
    Prediction d.Q k r ↑(cover d.m d.N d.R t j i n) (d.context.mark hn)
      (display d.X c₀ (partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i (n+1))) f
      (b₀^(spent u.l F.protect F.ratio.val (scene t) i (n+1)))
      (η*(spent u.l F.protect F.ratio.val (scene t) i (n+1))*b₀^(spent u.l F.protect F.ratio.val (scene t) i (n+1))) ∧
    x = Scalar.costs ((d.context.mark hn).reference d.P (physical d.T d.B t i)
      (Cut.Lattice.wall d.R d.T d.B (scene t) i n)
      (d.B*Cut.Lattice.wall d.R d.T d.B (scene t) i n)) k r u.β f

include d

set_option maxHeartbeats 2400000 in
theorem start (i : Chain (Contact.form t)) (x : ∀ v : ↥(group t (some (.inr i))), Ticket (d.Record v))
    (h : ∀ v : ↥(group t (some (.inr i))), d.Good v.val (x v)) :
    ∃ z, d.Prefix i 0 z ∧ Start u.G ξ (familyCost u.L a.C (group t (some (.inr i))) x) z := by
  have hi : 0 < (Contact.form t).2.2 i + 1 := Nat.succ_pos _
  have hm := d.context.schedule.mark i 0 hi
  have hh := d.together h (fun _ hv => Layout.band_inside hm.room d.context.protection
    d.context.room (Diagram.Forest.child_inside hv)) (d.context.children i)
  have he : spent u.l F.protect F.ratio.val (scene t) i 0 =
      E₀ (some (.inr i)) := by rw [spent,zero_mul,add_zero]
  rw [← he] at hh
  have hx := d.advance hi (d.context.childBundle i) hh
  have hy := d.context.children_mass d.P d.axis.fits d.axis.ratio d.mesh u.merge
    i k r (fun v => (x v).item) (fun _ => 0) (Tree.entry d.R d.T d.B (scene t) (.inr i))
  have hu := hy.trans (d.collect h)
  have hs := d.first hi (d.context.childBundle i) hh (z := familyCost u.L a.C _ x)
  simp only [Cut.Lattice.wall,pow_zero,one_mul] at hs
  refine ⟨_,⟨hi,_,hx,rfl⟩,?_⟩
  simpa only [Cut.Lattice.wall,pow_zero,one_mul] using hs hu

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
