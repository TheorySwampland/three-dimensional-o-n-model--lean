module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Seed
import Mathlib.Tactic.Positivity

/-! Insert the signed physical table before evolving the graph. The
vacuum and the bound refer to the same unaltered field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {r : Experiment.Rows L B}
    {η : Pattern 2 L.region}
open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

open TreeLaw (fixedRows factor signals)
open Frontier.Letter.Physical.Window (touching touch_iff)

variable {k : ℕ} {Z : Finset Site} (P : Reference.Sensor (Field 2) B)
    (t : Balance.Track B ρ J b G)

open UniqueCFT.Report (splice)
open Frontier.Letter.Activation (Label)
variable (g : (↥A → B) → ℝ) (a : Label (↥A) B)
    (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))

open Network Network.Flow Network.Diagram
open Precision.Forest (Second picture reading absolute)
open Frontier.Letter.Pairing (Limited Realized)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η₀ θ a₀ : Wide} {c : ℝ} {μ : FieldLaw 2}

open Frontier.Letter
open Frontier.Letter.Activation.Label (State)
open Frontier.Letter.Pairing (Two complexity)
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Real (exp)
variable {X : Finset Site} {u r : ℝ}
    (p : ∀ J : Finset ↥A, Fiber F u r X → (↥(raw A J) → B) → ℝ)
    (hg : ∀ y, g y ∈ Set.Icc 0 1) (hF : 1 ≤ F.cost)

variable {P p} (h : Signed (A := A) (F := F) (u := u) (r := r) (X := X) P μ c p)
include h t hl hd hg hF

theorem Signed.decoupled {C₀ C₁ : ℝ}
    (R : Activation.Patch (↥A) B F u r X η₀ θ C₁)
    (D : Finset ↥A → Precision.Seed.Bare F u r X η₀ θ C₀)
    (hr : R.Priced) (hn : ∀ J, (D J).Natural)
    (ha : η₀.val < a₀.val) (hb : a₀.val < θ.val) (hc : 0 < c) :
    ∃ f : Table.Map (State (↥A) B F u r X),
      (∀ w, Slot.price F η₀.val w.2.val * f w = signedRead ρ.kernel g p w) ∧
      ((R.total D).tighten ha hb).Decoupled
        ((R.total D).evolution ((R.total D).seed f)) c μ.toMeasure (signals P L ρ.kernel A) g := by
  let y := signedRead ρ.kernel g p
  let q := fun w : State (↥A) B F u r X => Slot.price F η₀.val w.2.val
  have hm : Measurable y := signed_measurable g p h.measured
  have hq : Measurable q := (Slot.measurable_price F η₀.val).comp
    (measurable_subtypeVal.comp measurable_snd)
  have hp (w) : 0 < q w := Slot.price_pos ..
  have hi (w) : ‖y w / q w‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp w),div_le_iff₀ (hp w),one_mul]
    refine (Signed.bound t g hl hd hg hF h η₀ w).high.trans ?_
    exact mul_le_of_le_one_right (hp w).le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg η₀.nonneg (by unfold complexity; positivity))))
  let f := Table.ofBound (fun w => y w / q w) (hm.div hq) 1 hi
  have he (w) : q w * f w = signedRead ρ.kernel g p w := by
    rw [show f w = y w / q w from Table.ofBound_apply ..,mul_div_cancel₀ _ (hp w).ne']
  refine ⟨f,he,(R.total D).seed_decoupled ha hb f (R.combine D hr hn) hc ?_ ?_⟩
  · intro w
    rw [show Slot.price F η₀.val ((R.total D).graph w) * f w = _ from he w]
    exact Signed.bound t g hl hd hg hF h a₀ w
  intro w hw hw'
  rw [show Slot.price F η₀.val ((R.total D).graph w) * f w = _ from he w]
  exact Signed.initial t g hl hd h w hw hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
