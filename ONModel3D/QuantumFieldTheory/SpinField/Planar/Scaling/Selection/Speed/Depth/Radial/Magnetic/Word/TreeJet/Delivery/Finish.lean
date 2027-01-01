module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Near
import Mathlib.Tactic.NormNum

/-! At the final mark the local mass uses only the inner radius. The mixed price still contains the outer prediction. -/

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
local notation "c₀" => Contact.fill b t d.p
local notation "F₀" => Cut.Scheme.branch (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t)

include d

set_option maxHeartbeats 2400000 in
theorem finish (i : Chain (Contact.form t))
    (x : ∀ v : ↥(group t (some (.inr i))), Ticket (d.Record v))
    (h : ∀ v : ↥(group t (some (.inr i))), d.Good v.val (x v)) :
    ∃ w, d.Good (.inr i) w ∧
      Control a.q u.G u.ε ξ (familyCost u.L a.C (group t (some (.inr i))) x)
        (tail (.inr i)) w.w w.p := by
  obtain ⟨_,⟨ht,f,hf,rfl⟩,w,p,hc,hw,_⟩ :=
    prefixes (n := (Contact.form t).2.2 i) (d.Prefix i) (d.start i x h) (fun _ hn => d.move hn)
  refine ⟨⟨f,w,p⟩,⟨?_,?_⟩,hc⟩
  · have hb := Layout.band_cover (d.context.small.trans (by norm_num)) ht
      (d.context.schedule.mark i _ ht).room
    have hm := spent_last (L := u.l) d.context.valid d.small.space.outer d.context.ratio i
    have hu := pow_le_pow_right₀ (u.growth_one V) hm
    have he : F₀ (.inr i) =
        partialCode (b.scheme (Contact.form t)) F.protect F.ratio.val (scene t) i
          ((Contact.form t).2.2 i+1) := by
      rw [Cut.Scheme.branch_eq _ d.small.space.outer d.context.ratio]
      rfl
    rw [he]
    exact hf.mono hb hu (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
      d.closed.nonneg) hu (pow_nonneg (zero_le_one.trans (u.growth_one V)) _)
      (mul_nonneg d.closed.nonneg (Nat.cast_nonneg _)))
  exact hw.symm.le.trans (le_add_of_nonneg_right (mul_nonneg
    (zero_le_one.trans u.reserve.rate.multiple) (hc.predicted_pos _)))

set_option maxHeartbeats 1600000 in
theorem charges :
    ∃ w : Direction, testNorm k r ((Contact.code b t).finish C c₀-w) ≤ ξ ∧
      ∃ y z, Prices F.protect F.ratio.val (scene t) a u.L u.G u.ε ξ (testNorm k r w) y z := by
  refine receipt d.small.space.outer d.context.ratio d.Record d.Good ?_ d.roots
  intro i x h
  cases i with
  | inl o => exact d.leg o x
  | inr l => exact d.finish l x h

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
