module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Check constant terms only at the finitely many positions used by the actual template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Flow.Mark (Book)
open Relay.Layout (Readout wall mark batch)
open TreeJet (Model Menu Measured StableLaw Located fare_reference)
open scoped Classical Topology

attribute [local instance] Panel.finite

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L D : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {ε H M M' δ c : ℝ} {F : Flow.Frame κ} {d : Fee κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f f' : Readout A Direction m N j ρ} {g g' : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F d.book ε r} {hi : i ≤ n}

local notation "v" => Layout.level F.ratio r i
local notation "Y" => h.plan.panel h.interior P
local notation "W" => wall L B R r i
local notation "z₀" => center 0 L p
local notation "χ" => Layout.precision d.u

structure Reading (d : Fee κ) (p : Site) (r : Spacing)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ) (M : ℝ) : Prop where
  cap : 1 ≤ M
  at_leg : ∀ x ∈ Restore.positions d.book, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    testNorm d.k d.r (f (mark p d.book.unit r x c) o) ≤ M ∧
    coeff 0 (f (mark p d.book.unit r x c) o) = g (mark p d.book.unit r x c) o

namespace Reading

variable (u : Reading d p (Layout.level F.ratio r i) f g M)
include u

omit [Fintype A] in
theorem word (z : κ) (w : (d.book.outer z).support)
    (o : ∀ l, TreeJet.Entry.Output A
      (Layout.array m N j p ρ d.book.unit v w.val.val w.val.val.outer l)) :
    testNorm d.k d.r (batch p d.book.unit v f w.val.val w.val.val.outer o) ≤ M^d.u.l ∧
    coeff 0 (batch p d.book.unit v f w.val.val w.val.val.outer o) =
      batch p d.book.unit v g w.val.val w.val.val.outer o := by
  have hx (l : Fin w.val.val.length) :=
    u.at_leg _ (Restore.rear_mem d.book z w l)
      (Flow.Pattern.inverted_high w.val l).2.le (w.val.val.label l) (o l)
  constructor
  · refine (WordJet.prod_le (WordJet.test_one d.k d.r).le univ
      (fun l => f (mark p d.book.unit v (w.val.val.outer l) (w.val.val.label l)) (o l))
      (B := fun _ => M) fun l _ => (hx l).1).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ u.cap ((Layout.length_rear d.u.budget z).1 w)
  rw [batch,batch,coeff_zero_eq_constantCoeff_apply,map_prod]
  exact prod_congr rfl fun l _ => (coeff_zero_eq_constantCoeff_apply _).symm.trans (hx l).2

theorem zero (h : Layout.Context K N j B n p R ρ F d.book ε r) (hi : i ≤ n)
    (z : κ) (x : ↥(Layout.domain m j) → A) :
    coeff 0 ((h.outside hi f g z).value x) = (h.outside hi f g z).observed x :=
  Layout.value_zero _ (fun w o => (u.word z w o).2) x

theorem bound (h : Layout.Context K N j B n p R ρ F d.book ε r) (hi : i ≤ n)
    (z : κ) : (h.outside hi f g z).Bound d.k d.r (2*M^d.u.l) (M^d.u.l) d.u.H := by
  have hg (w : (h.outside hi f g z).ι) (o : (h.outside hi f g z).alphabet w) :
      |(h.outside hi f g z).g w o| ≤ M^d.u.l := by
    have hw := u.word z w o
    exact (congrArg abs hw.2.symm).trans_le ((WordJet.test_constant ..).trans hw.1)
  refine ⟨(Layout.length_rear d.u.budget z).2,one_le_pow₀ u.cap,hg,
    fun w o => (u.word z w o).1,?_⟩
  intro w o
  rw [two_mul]
  refine (map_sub_le_add ..).trans (add_le_add (u.word z w o).1 ?_)
  rw [testNorm,radius_C,realNorm_eq]
  exact hg w o

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
