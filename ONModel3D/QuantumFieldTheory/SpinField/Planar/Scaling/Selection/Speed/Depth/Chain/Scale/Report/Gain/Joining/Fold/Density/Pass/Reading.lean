module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Read

/-! Read the centered signed remainder on one complete set of centers at the selected time. -/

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


def reading (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (V : Fields X q) (s : ℕ) (x : X) (t h k : ℕ)
    {n : ℕ} (G : ℕ → Word A n → Direction)
    (i M : ℕ) (hn : n ≤ M+h) (hm : M+h ≤ S s) :=
  coeff k (defect hκ hq F T s x (t+i) hn hm (G i)
    (Spread.bank hκ hq V s x (t+i) M h))

variable {n v : ℕ}

def origin (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (V : Fields X q) (s : ℕ) (x : X) (t h k : ℕ) (f : Word A v → Direction)
    (M : ℕ) (hv : v ≤ M+h) (hm : M+h ≤ S s) :=
  coeff k (defect hκ hq F T s x t hv hm f (Spread.bank hκ hq V s x t M h))

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem start (s : ℕ) (x : X) (t h k : ℕ) {f : Word A v → Direction}
    {G : ℕ → Word A n → Direction} (hv : v ≤ n) (hG : G 0 = crop hv f)
    (M : ℕ) (hn : n ≤ M+h) (hm : M+h ≤ S s) :
    reading hκ hq F T V s x t h k G 0 M hn hm =
      origin hκ hq F T V s x t h k f M (hv.trans hn) hm := by
  rw [reading,hG]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass
end
