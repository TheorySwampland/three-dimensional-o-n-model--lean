module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Error
import Mathlib.Tactic.Positivity

/-! Zero-order prediction on a fixed large panel for all
translations in a logarithmic time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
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
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)

variable [Nonempty A]

theorem predict (hw : Frame l L R S q hκ hc hν η)
    (k a B D : ℕ) (hk : 2 ≤ k) (ε : ℝ) :
    ∀ᶠ s in l, ∀ i, Near (2*D) (L s) (R s) i →
      let M := limit (B+1) (L s)
      let N := limit (wide (width m) B D) (L s)
      ∀ (F : Reverse.Row A (S s)), Update.Dual.Priced (q s (i+1)) k a (gain 1 (L s)) F →
        ∀ (hn : M ≤ N) (f : Test A M) {T : ℝ},
          normAt (q s i) (input 0 k) f ≤ T →
          ∀ v ∈ box N, ∀ (hv : τ (width m • v) (box M) ⊆ box (S s))
            (hu : τ v (box N) ⊆ box (S s)),
          |F (Reverse.predict hc hκ (hw.lower s) (S s) i (place hv f)) -
           F (place hu (Reverse.predict hc hκ (hw.lower s) N i (lift hn f)))| ≤ gain ε (L s)*T := by
  filter_upwards [chart hw (width m) B D,
    error hw 0 k a (wide (width m) B D) (2*D) hk one_pos ε] with s hC he i hi M N F hF hn f T hf v hv hw' hu
  have hm : Margin 0 M N := ⟨hC.span,fun h => (Nat.lt_irrefl _ h).elim⟩
  have h := he i hi F 0 hF
    ((zero_decays (Update.Ring.input_pos 0 (by omega : 0 < k))).mono le_rfl le_rfl (Offset.gain_pos ..).le)
    hv ⟨hC.square.trans hn,le_rfl⟩ hm hn hw' hu f hf
  rw [Update.Dual.reading_apply,Update.posterior_zero,Update.posterior_zero] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
