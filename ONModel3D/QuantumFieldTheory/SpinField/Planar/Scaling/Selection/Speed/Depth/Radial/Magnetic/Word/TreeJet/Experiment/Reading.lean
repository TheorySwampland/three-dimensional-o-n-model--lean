module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a given mark, extract all price and locality hypotheses from the calibrated experiment. -/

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
variable (d : Sheet A u t j k r V η ξ)
    (hn : n < (Contact.form t).2.2 i+1)
    {I : Type} [Fintype I]
    {Y : Kernel (↥(box (Survey.extentBox d.m j)) → A) I}
    (y : Entry.Bundle d.K j (j*Entry.cost d.N j) ↑(core d.m d.N d.R t j i n) Y)
local notation "S₀" => box (Survey.extentBox d.m j)
local notation "U₀" => (cover d.m d.N d.R t j i n : Set Site)
local notation "Z₀" => (core d.m d.N d.R t j i n : Set Site)
local notation "T₀" => d.context.mark hn
local notation "L₁" => Entry.left d.context hn d.f d.g
local notation "R₁" => Entry.right d.context hn d.f d.g
local notation "z₀" => physical d.T d.B t i
local notation "m₀" => Cut.Lattice.wall d.R d.T d.B (scene t) i n
local notation "G₀" => fun x w => d.axis.realization.gate (i,n,x,w)
local notation "W₀" => Contact.wall b t i n
local notation "F₀" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i n
local notation "c₀" => Contact.fill b t d.p
local notation "N₀" => spent u.l F.protect F.ratio.val (scene t) i n
local notation "E₀" => Kernel.reference T₀ d.P z₀ m₀ (d.B*m₀)
local notation "b₀" => u.growth V

include d
theorem depth : j ≤ Layout.budget d.m d.N * j :=
  Nat.le_mul_of_pos_left _ (by unfold Layout.budget; omega)

theorem scale : 1 ≤ d.B := Nat.cast_pos.mp
  ((sq_nonneg F.protect).trans_lt (d.context.ratio.trans_eq d.axis.ratio))

theorem radius (i : Chain (Contact.form t)) (n : ℕ) :
    0 < Cut.Lattice.wall d.R d.T d.B (scene t) i n :=
  lt_of_lt_of_le (by decide) (Layout.wall_large d.axis.fits i n)

include hn y

theorem residual : Residual d.Q T₀ Y d.P z₀ m₀ η :=
  Physical.Residual.enlarge (d.resolved d.context.interior d.P d.Q d.repeated d.measured d.weak
    (d.context.schedule.mark i n hn) (Layout.alignment d.axis.ratio d.mesh d.axis.fits i n)
    (d.axis.large i n hn) y.uses) d.square

set_option maxHeartbeats 1800000 in
theorem reading :
    Mark.Reading d.Q T₀ Y k r u.δ u.γ (u.γ*(8*D+1)*u.cap) η u.cap u.H Z₀ U₀ d.X c₀ W₀
      G₀ L₁ R₁ := by
  have hm := d.context.schedule.mark i n hn
  refine ⟨coe_subset.mpr Layout.nested,Entry.passage d.context.interior hm le_rfl d.transfer y,
    d.small.inverse hn, d.narrow.left d.context hn u.tuning.narrow.1.le (u.budget _),
    d.narrow.right d.context hn u.tuning.narrow.1.le (u.budget _),
    Entry.left_value d.context hn d.f d.g d.X c₀ d.actual,
    Entry.right_value d.context hn d.f d.g d.X c₀ d.actual,?_,?_,?_⟩
  · intro v w
    exact Entry.passage d.context.interior hm le_rfl d.inside (d.context.frontBundle hn v w)
  · intro v w
    exact (d.context.rearBundle hn v w).uses.mono
      (Set.compl_subset_compl.mpr (coe_subset.mpr Layout.nested))
  · intro v w
    exact d.stable (P := ((d.context.rear hn v w).read).join Y) d.depth
      (d.context.product_sensed hn le_rfl v w y)

omit y in
theorem dominance : (E₀).Domination u.M :=
  (T₀).dominates d.P z₀ (d.radius i n) (Nat.le_mul_of_pos_left _ d.scale) u.transport
    (d.context.mark_housed d.P d.axis.fits d.axis.ratio d.mesh hn)

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
