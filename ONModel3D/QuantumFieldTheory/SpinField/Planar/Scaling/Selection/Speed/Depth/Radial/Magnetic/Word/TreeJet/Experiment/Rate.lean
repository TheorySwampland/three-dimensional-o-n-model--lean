module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the same prefix at the first wall and all subsequent walls. -/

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
variable {f : I → Direction}
local notation "A₁" => Prediction d.Q k r Z₀ Y (display d.X c₀ F₀) f (b₀^N₀) (η*N₀*b₀^N₀)
local notation "Y₁" => Mark.output d.Q T₀ Y k r u.δ u.γ c₀ W₀ F₀ L₁ f
local notation "m₁" => spent u.l F.protect F.ratio.val (scene t) i (n+1)
local notation "P₁" => partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i (n+1)
local notation "A₂" => Prediction d.Q k r U₀ T₀ (display d.X c₀ P₁) Y₁ (b₀^m₁) (η*m₁*b₀^m₁)
include d hn

include y

set_option maxHeartbeats 1400000 in
theorem first {z : ℝ} (h : A₁) (hp : (Y.reference d.P z₀ m₀ m₀).mass k r f ≤ z) :
    Start u.G ξ z (Scalar.costs E₀ k r u.β Y₁) := by
  have hy := d.context.cover_housed d.P d.axis.fits d.axis.ratio d.mesh hn
    (y.uses.mono (coe_subset.mpr Layout.nested))
  have ha := d.link hn y (d.radius i n) le_rfl hy h
  exact Mark.first (d.reading hn y) u.tuning d.closed.nonneg ha u.reserve
    (d.dominance hn) u.block hp (d.errors.first _ (d.used hn))

set_option maxHeartbeats 1400000 in
theorem later {w : ℕ} (hw : 0 < w) (hm : w ≤ m₀) (hu : Y.Housed d.P z₀ w)
    (hs : ∀ o, DependsOn ((T₀).recentered d.P z₀ o) (box (w-1) : Set Site)ᶜ)
    (h : A₁) :
    Next a.q u.G u.ε ξ (Scalar.costs (Y.reference d.P z₀ w m₀) k r u.β f)
      (Scalar.costs E₀ k r u.β Y₁) := by
  have ha := d.link hn y hw hm hu h
  exact Mark.later (d.reading hn y) u.tuning d.closed.nonneg ha u.reserve
    (d.dominance hn) u.ceiling u.price (d.step hn y hw hm hu hs)
    (mul_nonneg u.surcharge_nonneg (mul_nonneg (zero_le_one.trans u.error) d.closed.nonneg))
    (d.errors.later _ (d.used hn))

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
