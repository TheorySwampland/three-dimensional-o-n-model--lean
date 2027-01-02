module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The actual ordinary panel and the full centered difference have uniform operator costs on the selected window. -/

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

open Density.Terminal (defect)

variable {a : ℕ → ℝ} {u₀ : ℕ → ℕ}

include b h in
theorem panel (hW : Window l a R S) (k : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ {u₀ : ℕ → ℕ},
      Bounded l a (fun s => (u₀ s:ℝ)) → ∀ d : ℕ, ∃ C,
      Bounded l a C ∧ ∀ᶠ s in l, 0 < C s ∧
        ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ R s, (i:ℝ) ≤ d*window a s →
        (∀ j < k, F s x j (R s+i) 1 = 0) ∧
        ∀ {n : ℕ} (hn : n ≤ S s), n ≤ u₀ s →
          Rate (q s (R s+i)) k r (C s) (panel_read hκ hq F s x (R s+i) hn) := by
  have hR : ∀ᶠ s in l, 0 < R s := by
    filter_upwards [Scope.starts hW 0] with s hs
    simpa only [Nat.cast_zero,zero_mul,Nat.cast_pos] using hs
  obtain ⟨r,t,h₀,h₁⟩ := Terminal.costs b h hR k
  obtain ⟨C,hC,h₁⟩ := h₁ 1 one_pos
  obtain ⟨_,_,_,h₂⟩ := Terminal.rows b h hR k
  obtain ⟨_,_,h₂⟩ := h₂ 1 one_pos
  have hC' := zero_lt_one.trans_le hC
  refine ⟨r,h₀,fun {_} hu d => ⟨_,Scope.weight hW.live hu t d hC'.le,?_⟩⟩
  filter_upwards [h₁,h₂] with s h₁ h₂
  refine ⟨by positivity,fun x hx i hi he =>
    ⟨fun j hj => (h₂ x hx i hi j hj.le).1.zero,?_⟩⟩
  intro n hn hN g D hD hg j hj
  refine (h₁ x hx i hi hn hD hg j hj).1.trans ?_
  rw [one_mul]
  gcongr

include b h in
theorem defect_rate (hW : Window l a R S) (k : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ {u₀ : ℕ → ℕ},
      Bounded l a (fun s => (u₀ s:ℝ)) → ∀ d : ℕ, ∃ C,
      Bounded l a C ∧ ∀ᶠ s in l, 0 < C s ∧
        ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ R s, (i:ℝ) ≤ d*window a s →
        ∀ {n : ℕ} (hn : n ≤ S s), n ≤ u₀ s →
        ∀ {g W' : Word A n → Direction} {D E : ℝ}, 0 < D → 1 ≤ E →
        Potential.Posterior.Envelope (q s (R s+i)) k r D g →
        Potential.Posterior.Envelope (q s (R s+i)) k r E W' →
        |coeff k (defect hκ hq F T s x (R s+i) le_rfl hn g W')| ≤ C s*D*E := by
  have hR : ∀ᶠ s in l, 0 < R s := by
    filter_upwards [Scope.starts hW 0] with s hs
    simpa only [Nat.cast_zero,zero_mul,Nat.cast_pos] using hs
  obtain ⟨r,t,h₀,h₁⟩ := Terminal.result b h hR k
  obtain ⟨C,hC,h₁⟩ := h₁ 1 one_pos
  have hC' := zero_lt_one.trans_le hC
  refine ⟨r,h₀,fun {_} hu d => ⟨_,Scope.weight hW.live hu t d hC'.le,?_⟩⟩
  filter_upwards [h₁] with s h₁
  refine ⟨by positivity,?_⟩
  intro x hx i hi he n hn hN g G D E hD hE hg hG
  have hE' := zero_lt_one.trans_le hE
  refine (h₁ x hx i hi le_rfl hn (g := g) hD hE ⟨0,?_⟩ hG).trans ?_
  · simpa only [sub_zero] using hg
  rw [one_mul]
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
