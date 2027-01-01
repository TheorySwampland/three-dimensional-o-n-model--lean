module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Extend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An arbitrarily small exponential remainder for each derivative
on every displaced test, even at the most stringent allowed cut. -/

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

theorem Frame.error (hw : Frame l L R S q hκ hc hν η)
    (d k a B t : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) (ε : ℝ) :
    ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i →
    let hp := positive (hw.lower s i) hκ
    ∀ (F : Row A (S s)) (H : Layers A),
    Priced (q s (i+1)) k a (gain 1 (L s)) F →
    Decays (q s i) (input d k) δ (gain 1 (L s)) H →
    ∀ {n M : ℕ} {v : Site}, v ∈ box (spread B (L s)) →
      M ∈ Set.Icc (L s^2) (Offset.room (wider B) (L s)) → Margin d n M →
      ∀ (hn : n ≤ M) (hf : τ (width m • v) (box n) ⊆ box (S s))
        (hv : τ v (box M) ⊆ box (S s)) (f : Test A n)
        {z T : ℝ}, gain (-(B:ℝ)) (L s) ≤ z → normAt (q s i) (input d k) f ≤ T →
        |reading hc hp d H F (place hf f) -
          F (place hv (posterior hc hp M d H (lift hn f)))| ≤
          gain ε (L s) * (z^t*T) := by
  obtain ⟨c,hc',C,hC,r,h⟩ := Translate.extend hν hw.ring m d k a hw.interior (by omega) hδ
  filter_upwards [hw.step,hw.time B,hw.capacity d B,hw.top.eventually_ge_atTop r,
    hw.top.eventually (tail_price m d a B t C hC hc' ε)] with s hs ht hS hr he i hi
  intro hp F H hF hH n M v hv hM hmargin hn hf hq f z T hz hT
  have hR : r ≤ M := hr.trans ((Nat.le_self_pow (by decide) _).trans hM.1)
  have h₂ := (Nat.mul_le_mul_left 2 (size_le hM.2)).trans hS
  have h₀ := hs i (ht i hi)
  have hv' := h hc hp (positive (hw.lower s (i+1)) hκ) h₀.1 h₀.2
    (hw.homogeneous s (i+1)) (gain_pos ..).le hF (gain_pos ..) hH hR hmargin hv h₂ hn hf hq f
  have hz' := (gain_pos ..).trans_le hz
  rw [← mul_assoc]
  exact hv'.trans (mul_le_mul (he M hM z hz) hT (Reverse.normAt_nonneg ..)
    (mul_nonneg (gain_pos ..).le (pow_nonneg hz'.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
