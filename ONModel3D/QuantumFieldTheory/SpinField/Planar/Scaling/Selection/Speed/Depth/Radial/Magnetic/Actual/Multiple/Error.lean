module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Extend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One recentered derivative on an exponentially large panel.
The offset and the support are paid only in the negligible tail. -/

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

theorem fee (m d B a : ℕ) (hC : 0 < C) :
    Bound (fun s => gain 1 s^d * (gain 1 s *
      (1+((2*Translate.size m d (limit B s) (limit B s):ℕ):ℝ))^a)*C) :=
  (((Bound.rate 1).pow d).mul ((Bound.rate 1).mul (((Bound.const zero_le_one).add
    (Bound.size m d B)).pow a))).mul (Bound.const hC.le)

variable [Nonempty A]

set_option maxHeartbeats 1000000 in
theorem error (hw : Frame l L R S q hκ hc hν η)
    (d k a B D : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) (ε : ℝ) :
    ∀ᶠ s in l, ∀ i, Near D (L s) (R s) i →
    let hp := positive (hw.lower s i) hκ
    ∀ (F : Reverse.Row A (S s)) (H : Layers A),
    Update.Dual.Priced (q s (i+1)) k a (gain 1 (L s)) F →
    Decays (q s i) (input d k) δ (gain 1 (L s)) H →
    ∀ {n M : ℕ} {v : Site}, v ∈ box (limit B (L s)) →
      M ∈ Set.Icc (L s^2) (limit B (L s)) → Margin d n M →
      ∀ (hn : n ≤ M) (hf : τ (width m • v) (box n) ⊆ box (S s))
        (hv : τ v (box M) ⊆ box (S s)) (f : Test A n)
        {T : ℝ}, normAt (q s i) (input d k) f ≤ T →
        |reading hc hp d H F (place hf f) -
          F (place hv (posterior hc hp M d H (lift hn f)))| ≤
          gain ε (L s)*T := by
  obtain ⟨c,hc',C,hC,r,h⟩ := Translate.extend hν hw.ring m d k a hw.interior (by omega) hδ
  filter_upwards [hw.step,hw.time D,fits hw (Bound.size m d B),hw.top.eventually_ge_atTop r,
    hw.top.eventually ((fee m d B a hC).pay hc' ε)] with s hs ht hS hr he i hi
  intro hp F H hF hH n M v hv hM hmargin hn hf hq f T hT
  have hR : r ≤ M := hr.trans ((Nat.le_self_pow (by decide) _).trans hM.1)
  have h₂ := Nat.mul_le_mul_left 2 (local_size (m := m) (d := d) hM.2)
  have h₀ := hs i (ht i hi)
  have hv' := h hc hp (positive (hw.lower s (i+1)) hκ) h₀.1 h₀.2
    (hw.homogeneous s (i+1)) (Offset.gain_pos ..).le hF (Offset.gain_pos ..) hH hR hmargin hv
    (h₂.trans hS) hn hf hq f
  refine hv'.trans (mul_le_mul (le_trans ?_ (he M hM.1)) hT (normAt_nonneg ..) (Offset.gain_pos ..).le)
  have hpos := Offset.gain_pos 1 (L s)
  rw [mul_assoc _ C, mul_assoc (gain 1 (L s)^d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr h₂)) a) (Offset.gain_pos ..).le) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
