module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! All posterior maps up to the peak radius share one bounded operator cost along the short time segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account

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
open Transition (Rate Small)

variable {a : ℕ → ℝ} {u₀ j : ℕ → ℕ}

open Backward (kernel)
open Estimate (Limit)
open Chain.Scale.Report.Gain.Carrier (Decays)

include b ht in
theorem full (ha : PositiveScale l a) (hu : Bounded l a (fun s => (u₀ s:ℝ)))
    (d k r : ℕ) (hr : 0 < r) :
    ∃ C, Bounded l a C ∧ ∀ᶠ s in l, 0 < C s ∧ ∀ x, ‖x‖ ≤ 1 →
      ∀ i < R s, (i:ℝ) ≤ d*window a s → ∀ M ≤ u₀ s,
      Limit (q s (R s+i)) (q s (R s+i+1)) k r (C s)
        (kernel hc (p s (R s+i)) (U s x (R s+i)) M) := by
  obtain ⟨e,C,hC,h₀⟩ := Estimate.segment_bound b ht k r hr
  have hC' := zero_lt_one.trans_le hC
  refine ⟨_,Scope.price ha (Scope.weight ha hu e d hC'.le) k,?_⟩
  filter_upwards [h₀] with s h₀
  refine ⟨Scope.price_pos _ (by positivity),?_⟩
  intro x hx i hi hd M hM f E hf
  have hE := (Reverse.normAt_nonneg ..).trans (hf 0 (Nat.zero_le _))
  refine (h₀ x hx i hi M hf).mono le_rfl le_rfl (mul_le_mul_of_nonneg_right ?_ hE)
  apply Scope.price_mono _ (by positivity)
  gcongr

include b in
theorem field (ha : PositiveScale l a) (d k r : ℕ) (hr : 2 ≤ r) :
    ∃ δ > (0:ℝ), ∃ C, Bounded l a C ∧ ∀ᶠ s in l, 1 ≤ C s ∧ ∀ x, ‖x‖ ≤ 1 →
      ∀ i ≤ R s, (i:ℝ) ≤ d*window a s → ∀ n < k,
      Decays (q s (R s+i)) r δ (C s) (U s x (R s+i) n).1 := by
  obtain ⟨δ,hδ,h₀⟩ := Marginal.Series.forward b k r hr
  obtain ⟨C,hC,h₀⟩ := h₀ 1 one_pos
  have hC' := zero_le_one.trans hC
  refine ⟨δ,hδ,_,(constant ha hC').mul (positive l a (Nat.cast_nonneg d)),?_⟩
  filter_upwards [ha.large,h₀] with s hs h₀
  refine ⟨one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs))),?_⟩
  intro x hx i hi hd n hn
  exact (h₀ x hx (R s+i) (by omega) n hn).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left (discount_le hd) hC')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
