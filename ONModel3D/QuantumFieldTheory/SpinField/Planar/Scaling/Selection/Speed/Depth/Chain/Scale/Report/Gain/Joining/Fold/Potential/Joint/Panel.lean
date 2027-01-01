module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Native

/-! Evaluate the abstract tests at the two adjacent rows of the unchanged expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

open Asymptotics WordJet
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius factor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Advance.Forward (span enough decays growth central_discount)
open Advance (panel_read)
open Actual.Update.Ring (Step)
open PowerSeries (coeff)
open Coordinate.Center (Native At)
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}

def Panel (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (R : ℕ → ℕ) (Y : Fields X q) (F : Laws A X S) (s : ℕ) (x : X) {n N : ℕ}
    (hN : combine N m ≤ S s) (hn : combine n m ≤ N/2)
    (k t r u : ℕ) (B D C E : ℝ) : Prop :=
  let i := R s
  let h₀ := positive (hq s i) hκ
  let h₁ := positive (hq s (i+1)) hκ
  Testing hc h₀ h₁ (point hκ (hq s) (Y s x) (F s x) i)
    (fun d => layers hκ (hq s) (Y s x) d (i+1))
    (rows h₀ (fun d => F s x d i) hN)
    (rows h₁ (fun d => F s x d (i+1)) ((le_combine N m).trans hN))
    (hn.trans (Nat.div_le_self _ 2)) (Nat.div_le_self N 2) (N/4) k t r u B D C E

variable {s t r z : ℕ} {x : X} {D₀ B₀ C δ : ℝ}
local notation "R₀" => R s
local notation "R₁" => (R s + 1)
local notation "q₀" => positive (hq s R₀) hκ
local notation "q₁" => positive (hq s R₁) hκ
local notation "H₀" => (fun d => layers hκ (hq s) (Y s x) d R₀)
local notation "H₁" => (fun d => layers hκ (hq s) (Y s x) d R₁)
local notation "baseN" => le_combine N m
local notation "halfN" => Nat.div_le_self N 2

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 1400000 in
theorem panel_of_tests (hN : combine N m ≤ S s) (hn : combine n m ≤ N/2)
    (hz : 0 < z) (ht₀ : 0 < t)
    (hD : 1 ≤ ((k:ℝ)+1)*D₀) (he : 2*(((k:ℝ)+1)*D₀)*δ ≤ E)
    (h₀ : Measured hκ hq F s x R₀ hN k r C)
    (h₁ : Measured hκ hq F s x R₁ ((baseN).trans hN) k r C)
    (h : Marginal.Sheet.Ready hc q₀ q₁ H₀ H₁ (Shift.outer N) k r E C)
    (hx : ‖x‖ ≤ 1)
    (hT : ∀ d ≤ k, At hκ hq (fun s => R s+1) Y F s N d t δ)
    (hR : ∀ d ≤ k, ∀ g : Word A (combine n m) → Direction,
      Posterior.Envelope (q s R₀) k z B₀ g →
      |coeff d (panel_read hκ hq F s x R₀ (hn.trans ((halfN).trans ((baseN).trans hN))) g) -
        coeff d (panel_read hκ hq F s x R₁ ((baseN).trans hN)
          (Posterior.reverse hκ hq hc Y F s x R₀ (hn.trans halfN) g))| ≤ E)
    (hC : ∀ g : Word A (combine n m) → Direction,
      Posterior.Envelope (q s R₀) k z B₀ g →
      Posterior.Clip (q s R₁) k (max (2*(2*r)) t) D₀ E halfN
        (Posterior.reverse hκ hq hc Y F s x R₀ (hn.trans halfN) g)) :
    Panel hκ hq hc R Y F s x hN hn k t r z B₀ D₀ C E :=
  testing hc q₀ q₁ (y := point hκ (hq s) (Y s x) (F s x) R₀) (H := H₁)
    (F := fun d => F s x d R₀) (T := fun d => F s x d R₁)
    hN hn hz ht₀ hD he h₀ h₁ h
    (fun d hd => hT d hd _ x hx) hR hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
