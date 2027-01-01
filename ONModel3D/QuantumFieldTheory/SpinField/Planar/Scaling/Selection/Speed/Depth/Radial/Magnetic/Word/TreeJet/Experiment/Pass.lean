module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Experiment.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply one annular transfer to a prefix, paying with the fixed growth rate and maintaining the same exterior comparison. -/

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

theorem used : N₀ ≤ full u.l (Contact.form t) :=
  (Nat.le_add_left _ _).trans (spent_wall d.small.space.valid d.small.space.outer
    d.small.space.wide i hn)

include y

set_option maxHeartbeats 1300000 in
theorem link {w : ℕ} (hw : 0 < w) (hm : w ≤ m₀) (hu : Y.Housed d.P z₀ w)
    (h : A₁) : Mark.Link d.Q T₀ Y k N₀ r η b₀ (u.rowFee V) u.M₀ Z₀ d.X c₀ W₀ F₀
      (Y.reference d.P z₀ w m₀) E₀ f := by
  have hb := u.growth_one V
  exact ⟨hb,u.rowFee_nonneg V d.closed.size,h,
    fun v => (d.closed.prefix_price d.small.space (u.budget _) (u.growth_fee V) hn v).2,
    fare_reference Y d.P d.hν d.measured z₀ hw u.forward hu m₀ f,
    (d.residual hn y).mass hw hm u.forward hu f (pow_nonneg (zero_le_one.trans hb) _)
      h.bound (d.B*m₀)⟩

set_option maxHeartbeats 1300000 in
theorem advance (h : A₁) : A₂ := by
  have hb := u.growth_one V
  have he := d.closed.nonneg
  have hv := spent_succ (L := u.l) (A := F.protect) (B := F.ratio.val) (x := scene t) (j := n) i
  have hw := pow_le_pow_right₀ hb hv
  have hc (v : κ) : testNorm k r (contraction c₀ W₀ F₀ v) ≤ u.coefficient V * b₀^N₀ :=
    (d.closed.contraction_bound d.small.space (u.budget _) (u.growth_fee V) hn v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans hb) _))
  have ha := Mark.predict (d.reading hn y) u.tuning he h (u.growth_step V) (le_max_left ..) hc
  exact ha.mono (Set.Subset.refl _) hw (mul_le_mul
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) he)
    hw (by positivity) (by positivity))

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
