module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Ordinary
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Bound the signed and ordinary reverse equations by two rapid errors uniformly over every permitted test box. -/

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

open Backward (signed_read change)

theorem discount_le {i t : ℕ} {D : ℝ} (h : (i:ℝ) ≤ D) :
    discount 1 (((t+i:ℕ):ℤ)-t) ≤ exp D := by
  simpa only [discount,Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast,one_mul] using
    (Real.exp_le_exp.mpr h)

set_option maxHeartbeats 1800000 in
include b h hr ht in
theorem reverse (k : ℕ) :
    ∃ r P : ℕ, 2 ≤ r ∧ ∀ {a : ℕ → ℝ}, PositiveScale l a → ∀ b₀ d : ℕ,
    ∃ ε τ, Rapid l a ε ∧ Rapid l a τ ∧ ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < R s, (i:ℝ) ≤ d*window a s →
      ∀ {n M : ℕ} (hn : n ≤ M) (hm : M ≤ S s), P*(1+n) ≤ M → radius a (b₀+2) s ≤ M →
      Rate (q s (R s+i)) k r (ε s) (fun f =>
        panel_read hκ hq F s x (R s+i) (hn.trans hm) f -
          panel_read hκ hq F s x (R s+i+1) hm
            (projection hc (p s (R s+i)) (U s x (R s+i)) hn f)) ∧
      ∀ {g : Word A n → Direction} {E : ℝ}, 0 < E →
      Potential.Posterior.Envelope (q s (R s+i)) k r E g →
      |coeff k (signed_read T s x (R s+i) (hn.trans hm) g) -
        (coeff k (signed_read T s x (R s+i+1) hm
          (projection hc (p s (R s+i)) (U s x (R s+i)) hn g)) +
         coeff k (panel_read hκ hq F s x (R s+i+1) hm
           (change hc (p s (R s+i)) (U s x (R s+i)) (W s x (R s+i)) hn g)))| ≤
        τ s * E := by
  obtain ⟨r,P,hr',c,hc',C,hC,h₀⟩ := ordinary b hr ht k
  obtain ⟨r',P',_,c',hc'',h₁⟩ := Backward.result b h hr ht k
  obtain ⟨B,hB,h₁⟩ := h₁ 1 one_pos
  refine ⟨max r r',max P P',hr'.trans (le_max_left ..),fun {a} ha b₀ d => ?_⟩
  have hD := positive l a (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,_,((constant ha hC.le).mul hD).times
    (rapid_radius ha (show 1 ≤ b₀+2 by omega) hc'),
    ((constant ha hB.le).mul hD).times
    (rapid_radius ha (show 1 ≤ b₀+2 by omega) hc''),?_⟩
  filter_upwards [h₀,h₁] with s h₀ h₁ x hx i hi hi' n M hn hm hP hM
  have hj : R s+i < 2*R s := by omega
  have hJ := discount_le (t := R s) hi'
  have hJ' := discount_pos 1 (((R s+i:ℕ):ℤ)-R s)
  constructor
  · intro f E hE hf j hj'
    refine (h₀ x hx _ hj hn hm ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hP)
      hE (hf.mono le_rfl (le_max_left ..) le_rfl) j hj').trans ?_
    gcongr
  intro f E hE hf
  refine (h₁ x hx _ hj hn hm ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hP)
    hE (hf.mono le_rfl (le_max_right ..) le_rfl)).trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
