module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Trial

/-! Apply one and the same variation bound to the joint terminal observation, the marked marginal and the reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Survey (shell thickness)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k r D : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {l : Filter ℕ} {a : ℕ → ℝ} {y : ℕ → X}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {w : List Signal.Mark} {ζ γ z₀ z₁ : ℝ}
local notation "B₀" => TreeJet.Layout.budget m 1
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "P" => p s (-(j:ℤ))
local notation "Q" => q s (-(j:ℤ))
local notation "mark" => fun c (x : A × Tag.Bits) => ζ * Tag.mark c x
local notation "T" => measured K Y mark w s j P (y s) z₀ z₁

def Tests (K : Channel (width m) (A × Tag.Bits))
    (U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X) (k s j : ℕ)
    (p : Letters (A × Tag.Bits)) (x : X) (δ : ℝ) : Prop :=
  ∀ S ⊆ box (Probe.size (TreeJet.Layout.budget m 1) j),
    ∀ {I : Type} [Fintype I] (F : I → (↥S → (A × Tag.Bits)) → ℝ),
      Survey.Sensed K (j^(TreeJet.Layout.budget m 1)) j (fun z o => F o z) →
        Panel.tested U s (-(j:ℤ)) p x univ F k ≤ δ

omit [Nonempty A] in
theorem tests (hv : Trace.Trial l a K p U y) (hD : 1 ≤ D) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l,
      let j := depth a D s
      Tests K U k s j (p s (-(j:ℤ))) (y s) (a s^r) := by
  filter_upwards [hv D hD B₀ r] with k hk
  filter_upwards [hk] with s hs j S hS I _ F hf
  exact hs S hS F j (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget; omega)) hf

set_option maxHeartbeats 850000 in
theorem sign (h : (T).Valid U) (hγ : 0 ≤ γ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : Expense.Record K g j w)
    (hb : ∀ i, |ζ| ≤ exp (γ*j) * √(base (Profile.test U s (-(j:ℤ))
      (Survey.reference K Y mark w i))))
    (hv : Tests K U k s j P (y s) δ) :
    ((T).table U h).Raw k (exp (γ*j)^2) (2*δ) := by
  exact Survey.raw K Y w ζ U s (-(j:ℤ)) P (y s) h.1 h.2
    (one_le_exp_iff.mpr (by positivity)) hb hδ
    (hv V hc.sites (Survey.joint K Y w) hc.joint)
    (fun i => hv V hc.sites (fun z : Survey.Output Y w (A × Tag.Bits) i × Bool =>
      Survey.reported K Y w i z.1 z.2) (hc.reported i))
    (fun i => hv V hc.sites (Survey.compared K Y w i) (hc.compared i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
