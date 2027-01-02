module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pass.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Recurs

/-! Initialize one short-panel trajectory by lifting the test from the prescribed observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Meet (PositiveScale window)
open Scope (Window)

open Meet.Taylor (table)
open Scope (scale reach Span peak)
open Density.Terminal (defect)


open Recovery.Layer.Band.Tree (le_combine)
open Actual.Update.Ring (moment_iff)

variable {n v k r : ℕ} {C : ℝ}

set_option maxHeartbeats 1000000 in
omit [Nonempty A] in
theorem lift {q : Letters A} (hp : ∀ S x, 0 < entries q S x)
    (hr : 0 < r) (hv : v ≤ n) (f : Word A v → Direction)
    (hf : BoundedJet (table q hp (box v)) k r C f) :
    BoundedJet (table q hp (box n)) k r C (crop hv f) := by
  rw [BoundedJet,moment_iff hp hr] at hf ⊢
  exact (Reverse.normAt_lift q r hv (fun x => WordJet.testNorm k 1 (f x))).le.trans hf

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem orbit (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (Y : Fields X q) (F : Laws A X S) (s : ℕ) (x : X) (a t : ℕ)
    (f : Word A n → Direction) :
    ∃ G : ℕ → Word A n → Direction, G 0 = f ∧ Ancestor.Spatial.Evolves hc hκ hq Y F s x a t G := by
  let G := Nat.rec (motive := fun _ => Word A n → Direction) f (fun i g =>
    Backward.kernel hc (positive (hq s (a+i)) hκ)
      (point hκ (hq s) (Y s x) (F s x) (a+i)) n (crop (le_combine ..) g))
  exact ⟨G,rfl,fun _ _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass
end
