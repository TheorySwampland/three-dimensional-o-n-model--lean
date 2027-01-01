module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Trimmed

/-! Read the actual centered insertion at arbitrary inner radii on a fixed outer test. -/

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
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}
open Posterior (crop channel)
open Cell (value)
open Update.Ring (combine_mono)
open Reverse (Test)

def before (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hc : Meet.Mixing.Interior K) (F : Laws A X S) (V : Fields X q)
    (s : ℕ) (x : X) (i : ℕ) {n u : ℕ}
    (hn : combine n m ≤ S s) (hu : u ≤ n) (f : Test A n) :=
  pair (panel_read hκ hq F s x i hn) (fun y => (channel hc n y).mean f)
    (crop (combine_mono m hu) (Cell.block hκ hq V s x i m u))

def after (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S)
    (V : Fields X q) (s : ℕ) (x : X) (i : ℕ) {n v : ℕ}
    (hn : n ≤ S s) (hv : v ≤ n) (f : Test A n) :=
  pair (panel_read hκ hq F s x (i+1) hn) f
    (crop hv (value hκ hq V s x (i+1) v))

variable {s t r z u' v : ℕ} {x : X} {D₀ B₀ C ε : ℝ}
local notation "R₀" => R s
local notation "R₁" => (R s + 1)
local notation "q₀" => positive (hq s R₀) hκ
local notation "q₁" => positive (hq s R₁) hκ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem panel_pair (hN : combine N m ≤ S s) (hn : combine n m ≤ N/2)
    (hi : n ≤ N/4) (ht : K.push (q s R₀) = q s R₁)
    (hr₀ : 0 < r) (ht₀ : 0 < t) (hz : 2*(2*(2*(2*r))) ≤ z)
    (hB : ((k:ℝ)+1)*B₀ ≤ C) (hb : 1 ≤ B₀) (hC : 32 ≤ C)
    (he : 0 ≤ E) (he' : E ≤ 1) (hε : ((k:ℝ)+1)*ε ≤ E)
    (h : Panel hκ hq hc R Y F s x hN hn k t r z B₀ D₀ C E)
    (hu : u' ≤ n) (hv : v ≤ n) (hn' : n ≤ N)
    (hV : Fits hκ hq hc Y V s x R₀ k z r (hu.trans hn') (hv.trans hn') B₀ ε)
    {f : Test A n} (hf : ∀ y, |f y| ≤ 1) :
    let h₀ := hn.trans ((Nat.div_le_self _ 2).trans ((le_combine N m).trans hN))
    testNorm k 1 (before hκ hq hc F V s x R₀ h₀ hu f -
      after hκ hq F V s x R₀ ((le_combine n m).trans h₀) hv f) ≤ C^16*E := by
  intro h₀
  obtain ⟨hg,hG,hZ,w,hw⟩ := hV
  exact trimmed hc q₀ q₁ (hN := hN) (hn := hn.trans (Nat.div_le_self _ 2))
    (hM := Nat.div_le_self N 2) (j := N/4)
    (F := fun d => F s x d R₀) (T := fun d => F s x d R₁)
    (y := point hκ (hq s) (Y s x) (F s x) R₀)
    (H := fun d => layers hκ (hq s) (Y s x) d R₁)
    (G := Cell.block hκ hq V s x R₀ m N) (Z := value hκ hq V s x R₁ N)
    (z := crop hv (value hκ hq V s x R₁ v))
    ht hr₀ ht₀ hz hB hi hb hC he he' hε h hf
    (hg.lifted (combine_mono m hu)) hG w hw hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
