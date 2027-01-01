module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Fare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Family
import Mathlib.Tactic.Positivity

/-! A branch ticket controls both weak tests against exterior readings and the positive local price. -/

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

abbrev Record (v : Branch (Contact.form t)) := Entry.Output A (t₀ v) → Direction

def Good (v : Branch (Contact.form t)) (x : Ticket (d.Record v)) : Prop :=
  Prediction d.Q k r (Z₀ v) (d.context.lastKernel v) (display d.X c₀ (F₀ v))
    x.item (b₀^(s₀ v)) (η*(s₀ v)*b₀^(s₀ v)) ∧
  ((d.context.lastKernel v).reference d.P (y₀ v-z₀) (r₀ v) 0).mass k r x.item ≤ amount u.L v x

variable {x : ∀ v : ↥(group t p), Ticket (d.Record v)}
    (h : ∀ v : ↥(group t p), d.Good v.val (x v))

theorem terminal (v : Branch (Contact.form t)) (l : Ticket (d.Record v))
    (hl : d.Good v l) : 0 ≤ amount u.L v l :=
  (Scalar.Charge.mass_pos ..).trans hl.2

def combine (x : ∀ v : ↥(group t p), Ticket (d.Record v))
    (z : ∀ v : ↥(group t p), Entry.Output A (t₀ v)) :=
  ∏ v, (x v).item (z v)

include h

theorem family_pos : 0 ≤ familyCost u.L a.C (group t p) x :=
  mul_nonneg (pow_nonneg (zero_le_one.trans a.edge) _)
    (prod_nonneg fun v _ => d.terminal v (x v) (h v))

theorem collect :
    (a.C)^(group t p).card *
      ∏ v : ↥(group t p), ((d.context.lastKernel v).reference d.P
        (y₀ v-z₀) (r₀ v) 0).mass k r (x v).item ≤ familyCost u.L a.C (group t p) x :=
  mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => Scalar.Charge.mass_pos ..)
    (fun v _ => (h v).2)) (pow_nonneg (zero_le_one.trans a.edge) _)

set_option maxHeartbeats 1500000 in
theorem together {U : Set Site} (bnd : ∀ v ∈ group t p, Z₀ v ⊆ U)
    (s : Entry.Family d.K j (Entry.cost d.N j) S₀ U (fun v : ↥(group t p) => t₀ v)) :
    Prediction d.Q k r U s.read (display d.X c₀ (Cut.Scheme.merge (group t p) F₀))
      (d.combine x) (b₀^(E₀ p)) (η*(E₀ p)*b₀^(E₀ p)) := by
  let G := group t p
  have hg : E₀ p = ∑ v : ↥G, s₀ v := (G.sum_attach _).symm
  rw [hg,display_merge,← G.prod_attach]
  constructor
  · have hh := Weight.product (univ : Finset ↥G)
      (f := fun v => display d.X c₀ (F₀ v))
      (g := fun v => report (d.context.lastKernel v) (x v).item)
      (w := fun v => s₀ v) (u := fun v => Z₀ v) (B := b₀) (η := η) (Q := d.Q)
      (k := k) (r := r) (fun v _ => (h v).1.link)
      (fun v _ w _ hvw => Layout.sibling d.context.valid d.context.protection d.context.ratio
        v.property w.property (fun hv => hvw (Subtype.ext hv)))
    have hj : report s.read (d.combine x) =
        ∏ v : ↥G, report (d.context.lastKernel v) (x v).item :=
      (report_independent (fun v : ↥G => d.context.lastKernel v)
        (fun v => (x v).item)).symm
    rw [hj]
    exact (Pair.mono hh (Set.iUnion_subset fun v => Set.iUnion_subset fun _ =>
      bnd v.val v.property) le_rfl le_rfl)
  intro z
  refine (WordJet.prod_le (test_one k r).le univ
    (fun v : ↥G => (x v).item (z v)) (B := fun v => b₀^(s₀ v)) fun v _ =>
      (h v).1.bound _).trans_eq ?_
  rw [prod_pow_eq_pow_sum]

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
