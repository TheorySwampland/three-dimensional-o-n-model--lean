module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the signed column and row estimates to the very same interior prefix at this mark. -/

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
local notation "G₂" => fun x w => d.axis.realization.gate (i,n,x,w)
local notation "W₀" => Contact.wall b t i n
local notation "F₂" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i n
local notation "c₀" => Contact.fill b t d.p
local notation "N₀" => spent u.l F.protect F.ratio.val (scene t) i n
local notation "E₀" => Kernel.reference T₀ d.P z₀ m₀ (d.B*m₀)
local notation "b₀" => u.growth V

open Stress.Fixed Stress.Fixed.Construction
local notation "X₀" => Short.inner d.hν d.R b.unit b.base b.left m₀
local notation "X₁" => Short.outer d.hν d.R b.unit b.base b.right m₀
include d hn y

set_option maxHeartbeats 2000000 in
theorem aligned :
    Physical.Aligned ν d.Q T₀ Y d.P z₀ d.B m₀ u.M₀ (u.Z*η) X₀ X₁
      (fun v => (L₁ v).real d.Q T₀) (fun v => (R₁ v).row d.Q Y) := by
  have he := d.closed.nonneg
  have hp := d.reading hn y
  refine Physical.align (F₀ := L₁) (G₀ := R₁) (U := Z₀)
    (δ := Replace.loss u.l u.H u.C D * η)
    d.hν d.measured (d.radius i n) d.scale
    (d.context.cover_housed d.P d.axis.fits d.axis.ratio d.mesh hn (y.uses.mono hp.subset))
    y.uses hp.remote (d.residual hn y) hp.ring.positive hp.column
    (fun v w => d.residual hn (d.context.frontBundle hn v w))
    he u.source (le_mul_of_one_le_left he u.error) ?_
    (fun v _ hm => Replace.column hn d.data (u.budget _) u.replacement u.positive v hm) ?_
  · have hh := mul_le_mul_of_nonneg_right u.left he
    change Replace.loss u.l u.H u.C D * η + u.H*(η * Entry.limit D u.l) ≤ u.Z * η
    linarith only [hh]
  intro v X z hz hx
  have h₀ := (abs_nonneg _).trans (hz.2 (exterior 0))
  exact (Replace.row hn d.data (u.budget _) v hz hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.right he) h₀)

set_option maxHeartbeats 1600000 in
theorem step {w : ℕ} (hw : 0 < w) (hm : w ≤ m₀) (hu : Y.Housed d.P z₀ w)
    (hs : ∀ o, DependsOn ((T₀).recentered d.P z₀ o) (box (w-1) : Set Site)ᶜ) :
    Scalar.Step (Y.reference d.P z₀ w m₀) E₀ q u.M (u.surcharge*(u.Z*η))
      (Scalar.sweep d.Q T₀ Y G₂ (fun v => (L₁ v).real d.Q T₀)
        (fun v => (R₁ v).row d.Q Y)) := by
  have h := Physical.step (d.aligned hn y) (d.axis.effective i n hn) hw hm hu hs
    u.forward (mul_nonneg (zero_le_one.trans u.error) d.closed.nonneg)
    u.fixed u.tuning.level u.row u.gap
  rw [d.rate] at h
  exact h

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
