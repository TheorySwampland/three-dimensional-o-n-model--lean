module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Rim
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Make one exterior covariance estimate available for all discarded centers in one common table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly

open Finset Reference Filter
open Real (exp)
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Scope (volume volume_one count)
open scoped Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {k r m n N M h P u : ℕ}

open WordJet (Direction)
open Actual.Jet (point Fields Laws)
open Actual.Update.Power (Pair)
open Actual.Update.Ring (combine_mono combine_add)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop block_place)
open Backward (kernel covariance change)
open Potential.Posterior (projection projection_eq)
open Estimate (Limit)
open Scope (Space)
open Spread (bank packet)
open Meet.Reading (positive)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ B D E L J Q G : ℝ} {d : ℕ}
    {K : Channel (width m) A} {S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (V : Fields X q) (T : Laws A X S) (s : ℕ) (x : X) (i : ℕ)
    (hc : Meet.Mixing.Interior K) (y : ℕ → Pair A (S s))

local notation "p₀" => positive (hq s i) hκ
local notation "p₁" => positive (hq s (i+1)) hκ
local notation "R₀" => kernel hc p₀ y N
local notation "v₀" => Potential.Cell.value hκ hq V s x i
local notation "v₁" => Potential.Cell.value hκ hq V s x (i+1)
local notation "V₀" => bank hκ hq V s x i (combine M m) h
local notation "V₁" => bank hκ hq V s x (i+1) M h
local notation "Y₀" => point hκ (hq s) (V s x) (T s x) i

open Chain.Scale.Report.Gain.Carrier (Decays)
open Far (Away order fee margin)
open PowerSeries (coeff)

def Screen (k r M N : ℕ) (H Z : ℝ) : Prop :=
  ∀ {n : ℕ} (hn : n ≤ N), margin k*n ≤ M →
    ∀ {G : Word A (combine N m) → Direction} {f : Word A n → Direction}
      {U D : ℝ}, 1 ≤ U → Z ≤ U → 0 < D →
    (∀ j ≤ k, Away m N M (fun x => coeff j (G x))) →
    Potential.Posterior.Envelope (q s i) k (order k r) U G →
    Potential.Posterior.Envelope (q s i) k (order k r) D f →
    Potential.Posterior.Envelope (q s (i+1)) k r (fee k*(U^(k+1)*D*H))
      (covariance hc p₀ y N G (Potential.Posterior.crop (hn.trans (le_combine ..)) f))

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable [Nonempty A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ}

include hκ in
theorem guard (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hδ : 0 < δ) (b k : ℕ) :
    ∃ ρ > (0:ℝ), ∀ᶠ M : ℕ in atTop,
      ∀ {s i : ℕ} (y : ℕ → Pair A (S s)) {Z : ℝ},
      Actual.Update.Ring.Step ν hc (q s i) (q s (i+1)) (display hν).choose →
      (∀ d < k, Decays (q s i) (order k r) δ Z (y d).1) →
      ∀ {N : ℕ}, M ≤ N → N ≤ b*M →
      Screen hκ hq s i hc y k r M N (exp (-(ρ*M))) Z := by
  obtain ⟨ρ,hρ,hg⟩ := Far.guard_wide b hν m k r hr hδ
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hg] with M hg s i y Z ht hY N hM hN n hn hm G f U D hU hZ hD h₁ h₂ h₃
  exact hg hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ) (y := y)
    ht hU hD (fun d hd => (hY d hd).mono le_rfl le_rfl hZ)
    hM hN hn hm h₁ h₂ h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
