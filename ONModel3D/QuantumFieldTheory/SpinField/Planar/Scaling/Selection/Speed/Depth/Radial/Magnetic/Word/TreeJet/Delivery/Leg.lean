module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Ticket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A true leg is read directly from its calibrated sensor. No wall step is needed. -/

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

include d

theorem nonnegative : 0 ≤ ξ :=
  (mul_nonneg d.closed.nonneg
    (pow_nonneg (zero_le_one.trans (u.growth_one V)) _)).trans d.errors.reading

set_option maxHeartbeats 1400000 in
theorem leg (o : Leg (Contact.form t)) (x : ∀ v : ↥(group t (some (.inl o))),
    Ticket (d.Record v)) :
    ∃ w, d.Good (.inl o) w ∧
      Control a.q u.G u.ε ξ (familyCost u.L a.C (group t (some (.inl o))) x)
        (tail (.inl o)) w.w w.p := by
  let v : Branch (Contact.form t) := .inl o
  have hD := u.height
  have hh : 0 ≤ 6*D := by positivity
  have hf (z) : testNorm k r (d.f (.inl o) z) ≤ 6*D :=
    d.narrow.price (.inl o) (by trivial) z
  have hw : 1 ≤ s₀ v := by
    rw [steps_eq d.context.valid d.small.space.outer d.context.ratio]
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hb : 6*D ≤ b₀^(s₀ v) := by
    exact (u.growth_leaf V).trans ((pow_one _).symm.le.trans
      (pow_le_pow_right₀ (u.growth_one V) hw))
  have h₀ : group t (some v) = ∅ :=
    Diagram.Forest.no_child_leg d.small.space.outer d.context.ratio _
  have hp : familyCost u.L a.C (group t (some v)) x = 1 := by
    unfold familyCost
    have hempty : IsEmpty ↥(group t (some v)) :=
      ⟨fun w => by exact (Finset.eq_empty_iff_forall_notMem.mp h₀ w.val) w.property⟩
    rw [Fintype.prod_empty,mul_one,card_eq_zero.mpr h₀,pow_zero]

  refine ⟨⟨d.f (.inl o),fun _ => 6*D,fun _ => 0⟩,⟨⟨?_,fun z => (hf z).trans hb⟩,?_⟩,?_⟩
  · have he : display d.X c₀ (F₀ v) =
        report (d.context.lastKernel v) (d.f (.inl o)) := by
      unfold v
      rw [Cut.Scheme.branch_eq _ d.small.space.outer d.context.ratio,
        Cut.Scheme.step,display_word,Multiset.map_singleton,Multiset.prod_singleton]
      exact d.actual (.inl o) (by trivial) (d.context.last v).within
    rw [he]
    have hloc : Located (d.context.lastKernel v) (Z₀ v) := (d.context.last v).uses
    exact (Pair.refl (hloc.guard (d.f (.inl o)) hh hf)).mono (Set.Subset.refl _) hb
      (mul_nonneg (mul_nonneg d.closed.nonneg (Nat.cast_nonneg _)) (hh.trans hb))
  · simp only [amount,price,mul_zero,add_zero]
    exact Scalar.Charge.mean_bound _ hf
  · have ha : 6*D ≤ u.G*familyCost u.L a.C (group t (some v)) x + ξ := by
      rw [hp,mul_one]
      exact (u.leaf.trans u.final).trans (le_add_of_nonneg_right d.nonnegative)
    exact first_control hh le_rfl ha (hh.trans ha)

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
