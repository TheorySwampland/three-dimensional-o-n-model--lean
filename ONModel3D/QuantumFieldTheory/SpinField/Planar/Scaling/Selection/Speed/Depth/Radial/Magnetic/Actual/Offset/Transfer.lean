module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Walk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One step of the walk uses the same centered parent test at
all translations by a whole number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Row A N} {C : ℝ} {i : ℕ}

open Reverse (predict predict_contract normAt_lift)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)

omit [Nonempty A] in
theorem transmit (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q₀ i) κ)
    (ht : K.push (q₀ i) = q₀ (i+1)) (hk : 1 ≤ k) (hn : n ≤ M)
    {f : Test A n} (hf : Input (q₀ i) k t u z T f) :
    Input (q₀ (i+1)) k t u z T (predict hc hκ hq M i (lift hn f)) := by
  refine ⟨hf.positive,hf.small,hf.amplitude,
    (predict_contract hc hκ hq hk ht _).trans ?_,
    (predict_contract hc hκ hq le_rfl ht _).trans ?_⟩
  · rw [normAt_lift]
    exact hf.high
  rw [normAt_lift]
  exact hf.low

set_option maxHeartbeats 1200000 in
theorem Frame.transfer (hw : Frame l L R S q hκ hc hν η)
    (k a j B t u : ℕ) (hk : 2 ≤ k) (hj : input 0 k ≤ j) (ε : ℝ) :
    ∀ᶠ s in l, ∀ i, Near (2*B) (L s) (R s) i →
    ∀ (F : Row A (S s)), Priced (q s (i+1)) k a (gain 1 (L s)) F →
    ∀ n, n+depth m (L s) ≤ Offset.room (wider B) (L s) →
    ∀ r ∈ box m, ∀ (f : Test A n) {z T : ℝ}, gain (-(B:ℝ)) (L s) ≤ z →
    Input (q s i) j t u z T f →
    ∃ g : Test A (n+depth m (L s)), Input (q s (i+1)) j t u z T g ∧
      ∀ p ∈ box (spread B (L s)),
      (τ p (box (n+depth m (L s))) ⊆ box (S s)) ∧
      ∀ (h : τ (width m • p+r) (box n) ⊆ box (S s))
        (h' : τ p (box (n+depth m (L s))) ⊆ box (S s)),
      |F (predict hc hκ (hw.lower s) (S s) i (place h f)) -
        F (place h' g)| ≤ gain ε (L s)*(z^t*T) := by
  filter_upwards [hw.step,hw.time (2*B),hw.capacity 0 (2*B),
    hw.error 0 k a (2*B) t hk one_pos ε] with s hs ht hS he
  intro i hi F hF n hn r hr f z T hz hf
  have hh := (hs i (ht i hi)).1
  have h₁ : 1 ≤ j := by
    have := (Update.Ring.input_two 0 (by omega : 0 < k)).trans (Update.Ring.input_le _ _)
    omega
  have h₂ := hf.placed (positive (hw.lower _ _) hκ) hh.homogeneous h₁ (move_inside hr (le_refl (m+n)))
  let M := n+depth m (L s)
  have hM : M ∈ Set.Icc (L s^2) (Offset.room (wider (2*B)) (L s)) :=
    ⟨by unfold M depth; omega,hn.trans (room_mono (by unfold wider; omega : wider B ≤ wider (2*B)) _)⟩
  have hm : Margin 0 (m+n) M := by unfold Margin M depth; omega
  have h₃ : m+n ≤ M := by unfold M depth; omega
  refine ⟨_,transmit hc hκ (hw.lower s) hh.push h₁ h₃ h₂,fun p hp => ?_⟩
  have hB : B ≤ 2*B := by omega
  have hp' := box_subset (spread_mono hB _) hp
  obtain ⟨h₄,h₅⟩ := covers hS hp' hM.2
  have h₆ := (Finset.map_subset_map.mpr (box_subset h₃)).trans h₅
  refine ⟨h₄,fun h h' => ?_⟩
  have h₇ := he i hi F 0 hF
    ((zero_decays (Update.Ring.input_pos 0 (by omega : 0 < k))).mono le_rfl le_rfl (gain_pos ..).le)
    hp' hM hm h₃ h₆ h' _ ((gain_mono (neg_le_neg (Nat.cast_le.mpr hB)) _).trans hz)
    ((Reverse.normAt_mono _ hj _).trans h₂.high)
  rw [translated m h hr h₆]
  rw [Update.Dual.reading_apply,Update.posterior_zero,Update.posterior_zero] at h₇
  exact h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
