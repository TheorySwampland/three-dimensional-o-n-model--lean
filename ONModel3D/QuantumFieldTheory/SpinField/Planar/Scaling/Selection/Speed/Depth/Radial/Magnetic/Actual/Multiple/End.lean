module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The terminal estimate only pays the remaining displacement,
even when the working panel has a much larger radius. -/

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

open Reverse (band band_apply lift_lift lift_self normAt_lift normAt_sub predict_contract along)
open Finset
variable [Nonempty A] {e : ℝ} {L₀ t₀ : ℕ}

open Actual.Drift (Change)
variable {F₀ W₀ : ℕ → Reverse.Row A N} {c ω P₀ : ℝ}


set_option maxHeartbeats 1400000 in
theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (m a B u : ℕ)
    (hk : 2 ≤ k) (δ : ℝ) :
    ∃ A₀ : ℕ, ∀ D : ℕ, ∀ᶠ o : ℕ in atTop,
    ∀ {K : Channel (width m) A} {κ ε : ℝ} {N n t i t₀ : ℕ}
      {Y : ℕ → Reverse.Row A N} {v : Site} {q₀ : ℕ → Letters A}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q₀ i) κ)
      (z : Chart (width m) B D o N) (hv : v ∈ box B) (ht : t ≤ D*o)
      (hn : n ≤ (limit (wide (width m) B D) o)) (f : Test A n),
      (0:Site) ∉ K.cell → 0 < m → ε ≤ (Reverse.charge hν).choose →
      Chain.Scale.Report.Gain.Temporal.Realized ν hc (q₀ i) ε (Reverse.charge hν).choose_spec.2.choose t₀ →
      (∀ j < t₀, K.push (q₀ (i+j)) = q₀ (i+j+1)) →
      n ≤ limit B o → Homogeneous (q₀ (i+t₀)) → A₀*o ≤ t₀ → t₀ ≤ t → t-t₀ ≤ u*o →
      Update.Dual.Priced (q₀ (i+t₀)) k a (gain 1 o) (Y (i+t₀)) →
      |Multiple.path hc hκ hq z hv ht hn f i Y t₀| ≤ gain (δ-1) o*normAt (q₀ i) (2*k) f := by
  obtain ⟨ω,hω,h⟩ := (Reverse.charge hν).choose_spec.2.choose_spec k hk
  obtain ⟨P,hP,h⟩ := h a
  obtain ⟨A₀,hA⟩ := terminal a B (width m*u+1) hP hω δ
  refine ⟨A₀,fun D => ?_⟩
  filter_upwards [hA,stretch (width m) B u] with o hA hu K κ ε N n t i t₀ Y v q₀ hc hκ hq
    z hv ht hn f ho hm hε hr he hn' hh ha h₀ h₁ hY
  have hp : (width m)^(t-t₀) • v ∈ box (limit (width m*u+1) o) := hu _ h₁ _ hv
  have hc' : Reverse.Cost (q₀ (i+t₀)) k a (rate a (width m*u+1) o)
      (gap z.fit (z.place ((Nat.sub_le t t₀).trans ht) hv) (Y (i+t₀))) := by
    by_cases hs : limit (width m*u+1) o ≤ (limit (wide (width m) B D) o)
    · exact gap_cost (positive (hq _) hκ) hh (by omega) (Offset.gain_pos ..).le hY hp
        (by have := z.cover; omega)
    have he := gap_cost (positive (hq _) hκ) hh (by omega) (Offset.gain_pos ..).le hY
      (z.shift _ ((Nat.sub_le t t₀).trans ht) _ hv) (by have := z.cover; omega : (limit (wide (width m) B D) o)+(limit (wide (width m) B D) o) ≤ N)
    exact he.mono (rate_pos ..) le_rfl le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr (le_of_not_ge hs))) _) (by norm_num))
      (Offset.gain_pos ..).le)
  have hM := z.span
  have h₄ := z.depth
  have hl := z.ample
  have hv := h hc hκ (fun j => hq (i+j)) hn ho hm hε hr he (le_refl t₀)
    (by omega) (by omega) (z.price _ (h₀.trans ht)) (rate_pos ..) hc' f
  exact hv.trans (mul_le_mul_of_nonneg_right (hA n hn' t₀ ha) (normAt_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
