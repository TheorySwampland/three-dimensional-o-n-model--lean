module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Along
import Mathlib.Tactic.Positivity

/-! Transfer the centered insertion on the actual moving rows for each basis direction. -/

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

open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hnative : ∀ k, Native l hκ hq (fun s => R s+1) Y F k)
open Reverse (Test)

def Returns (a : ℕ → ℝ) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hc : Meet.Mixing.Interior K) (R : ℕ → ℕ) (F : Laws A X S) (V : Fields X q)
    (k B s : ℕ) (E : ℝ) : Prop :=
  ∀ n ≤ radius a B s, ∀ hn : combine n m ≤ S s, ∀ {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n),
    window a s ^ 2 ≤ u → window a s ^ 2 ≤ v →
    ∀ x, ‖x‖ ≤ 1 → ∀ f : Test A n, (∀ y, |f y| ≤ 1) →
    testNorm k 1 (before hκ hq hc F V s x (R s) hn hu f -
      after hκ hq F V s x (R s) ((le_combine n m).trans hn) hv f) ≤ E

variable (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (he : Screen ν η)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
include b hp ht ha hr hS hν ht' hnative h he in
theorem returns (k B p : ℕ) :
    ∀ᶠ s in l, Returns a hκ hq hc R F (Center.corrected hκ hq F V) k B s (a s^p) := by
  obtain ⟨t,r,z,M,ht₀,hr₀,hz,D₀,_,C,hC,hwork⟩ :=
    available b hp ht ha hr hS hν ht' hnative k B
  obtain ⟨E,hE,hp₀⟩ := final_price ha C hC p
  obtain ⟨ε,_,hε⟩ := pay ha (Shift.Scale.constant ha (by positivity : 0 ≤ (k:ℝ)+1)) hE
  have hf := cutoffs b ht ha hr h he k z r hr₀ hz ε
  filter_upwards [hwork E hE,ht,hf,ha.large,hp₀,hε,room_time ha hr (M := 1) le_rfl]
    with s h₀ h₁ h₂ h₃ h₄ h₅ h₆ n hn hn' u v hu hv hu' hv' x hx f hf
  obtain ⟨h₇,h₈,hN,hroom⟩ := h₀
  obtain ⟨hi,hbound,hready⟩ := hroom n hn
  have hh := hi.trans (Nat.div_le_self _ _)
  have ht₁ := (h₁ (R s) (by omega)).push
  have hb : 1 ≤ exp (window a s) := Real.one_le_exp (zero_le_one.trans h₃)
  have hu₀ : tolerance a E s ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hE (zero_le_one.trans h₃)))
  exact (panel_pair hN hbound hi ht₁ (by omega : 0 < r) (by omega : 0 < t) hz
    h₈ hb h₇ (tolerance_pos a E s).le hu₀ h₅ (hready x hx)
    hu hv hh (h₂ x hx (hu.trans hh) (hv.trans hh) hu' hv') hf).trans h₄

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem moving_returns (bg : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hnative : ∀ d, Native g hκ hq (fun s => R s+1) Y F d)
    (h : Column g R β hc hκ hq hh D hN hs ξ Y F V T) (he : Screen ν η)
    (hj : Tendsto j l g) (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S (j s)) (k B p : ℕ) :
    ∀ᶠ s in l, Returns a hκ (q := q ∘ j) (S := S ∘ j) (fun s => hq (j s)) hc
      (R ∘ j) (fun s => F (j s)) (fun s => Center.corrected hκ hq F V (j s))
      k B s (a s^p) :=
  returns (along_series bg hj) hp (hj.eventually ht) ha hr hS hν (hj.eventually ht')
    (fun d => along_native (hnative d) hj) (along_column h hj) he k B p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
