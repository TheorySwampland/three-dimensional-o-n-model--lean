module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Merge all root records once under the free state. Projected atom prices bound the remaining signed expectation. -/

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

set_option maxHeartbeats 1700000 in
theorem roots (x : ∀ v : ↥(group t none), Ticket (d.Record v))
    (h : ∀ v : ↥(group t none), d.Good v.val (x v)) :
    ∃ w : Direction, testNorm k r ((Contact.code b t).finish C c₀-w) ≤ ξ ∧
      testNorm k r w ≤ u.G * familyCost u.L a.C (group t none) x + ξ := by
  let z := d.combine x
  have hc := d.together h (fun _ _ => Set.subset_univ _) d.context.root
  have hr : E₀ none = full u.l (Contact.form t) :=
    roots_eq d.context.valid d.small.space.outer d.context.ratio
  rw [hr] at hc
  let w := d.Q.law (report d.context.root.read z)
  refine ⟨w,?_,?_⟩
  · rw [← sub_add_sub_cancel _ (d.Q.law (display d.X c₀ (Contact.code b t)))]
    exact (map_add_le_add ..).trans ((add_le_add
      (d.closed.closed d.small.space (u.budget _) (u.growth_fee V)) hc.link.close).trans
      d.errors.branch)
  have ht := d.stable (P := d.context.root.read) d.depth (d.context.root_sensed le_rfl)
  have hb := zero_le_one.trans (u.growth_one V)
  have hn := ht.bound z (pow_nonneg hb _) hc.bound
  have he := d.context.root_fare d.P d.axis.fits d.axis.ratio d.mesh d.Q d.measured
    u.merge d.hν k r (fun v => (x v).item) (fun _ => 0)
  refine hn.trans (add_le_add ?_ d.errors.reading)
  exact mul_le_mul u.bound (he.trans (d.collect h)) (d.Q.fare_nonneg ..)
    (zero_le_one.trans u.reserve.rate.full)

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
