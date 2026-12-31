module

import Mathlib.Tactic.Linarith

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! The physical scale ratio is read by two legal magnetic pairs. Sampling their quotient requires only the nonvanishing of the second pair at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print


open Filter
open Network.Flow (Wide Fit Tuning Legal)
open Network.Flow.Mark (Trace datum datum_analytic)
open Network.Flow.Slot (Gauge factor factor_formula tuned_of_power)
open Critical (Spacing)
open scoped Topology

variable {ι κ J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Network.Flow.Frame κ} {η : Wide} {o : F.Tables} {N : Tuning κ} {Δ : ℝ}
    {x : (ι → ℝ) → Network.Table.Map F.Tone} {χ : ℝ → J} {t : Trace ι J}

theorem legal_pair (h : Fit F) (n : ℕ) (i : Fin 2) :
    Legal F.protect F.ratio.val (F.gaugePair n i).2 := by
  let a := if i = 0 then F.ends.unit else F.finer n * F.ends.unit
  have ha : a.val ≤ F.ends.unit.val := by
    unfold a
    split_ifs
    · exact le_rfl
    exact mul_le_of_le_one_left F.ends.unit.property.le (F.finer_le n)
  have hb := mul_le_mul_of_nonneg_left ha h.pos.le
  exact Network.Flow.Frame.couple_legal (a := a) (b := F.ends.unit) (by linarith only [h.tiny,hb])

theorem tuned_pair (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m) (n : ℕ) (i : Fin 2) :
    F.Tuned (F.gaugePair n i) := by
  obtain ⟨m,hm⟩ := hm
  have he := tuned_of_power F hm
  have hg : (F.finer n * F.ends.unit).val = F.period^(-((n:ℕ):ℤ)+m) := by
    rw [zpow_add₀ F.period_pos.ne',zpow_neg,zpow_natCast,← hm]
    rfl
  intro j
  change Fin 2 at j
  fin_cases j
  · by_cases hi : i = 0
    · subst i
      exact he
    change F.period^F.octave (if i = 0 then F.ends.unit else F.finer n * F.ends.unit).val =
      (if i = 0 then F.ends.unit else F.finer n * F.ends.unit).val
    rw [ite_eq_right hi]
    exact tuned_of_power F hg
  exact he

omit [Algebra ℝ J] in
theorem Character.unit (h : Character χ) {d : ℝ} (hd : 0 < d) : IsUnit (χ d) :=
  ⟨⟨_,_,(mul_comm ..).trans (h.inv hd),h.inv hd⟩,rfl⟩

theorem take_factor (h : Gauge o η Δ) (hp : F.Paid N F.bound)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (ρ : J →+* ℝ) (hρ : ∀ f, ρ (t.take f) = f 0) (hc : Character χ)
    (he : ∀ i, t.diagram o η x (F.gaugePair F.long i) =
      χ (if i = 0 then F.ends.unit else F.finer F.long * F.ends.unit).val * χ F.ends.unit.val) :
    t.take (factor o η ∘ x) = χ F.ratio.val := by
  let P := fun i => datum o η x (F.gaugePair F.long i)
  have h₀ : t.take (P 0) = χ F.ends.unit.val * χ F.ends.unit.val := he 0
  have h₁ : t.take (P 1) = χ (F.ratio.val⁻¹ * F.ends.unit.val) * χ F.ends.unit.val := he 1
  have hu : IsUnit (t.take (P 1)) := by
    rw [h₁]
    exact (hc.unit (mul_pos (inv_pos.mpr F.ratio.property) F.ends.unit.property)).mul
      (hc.unit F.ends.unit.property)
  have hn : P 1 0 ≠ 0 := by rw [← hρ (P 1)]; exact (hu.map ρ).ne_zero
  have hg : AnalyticAt ℝ (factor o η ∘ x) 0 := h.analytic.comp_of_eq hx hx₀
  have ha : AnalyticAt ℝ (P 1) 0 := datum_analytic o η hx _
  have ht : Tendsto x (𝓝 0) (𝓝 (F.slice o η.width)) := hx₀ ▸ hx.continuousAt.tendsto
  have hm : t.take (factor o η ∘ x) * t.take (P 1) = t.take (P 0) := by
    rw [← t.mul hg ha]
    apply t.congr
    filter_upwards [ht.eventually (factor_formula o η hp),ha.continuousAt.eventually
      (eventually_ne_nhds hn)] with z hz hn'
    change factor o η (x z) * P 1 z = P 0 z
    rw [hz]
    exact div_mul_cancel₀ _ hn'
  apply hu.mul_right_cancel
  rw [hm,h₀,h₁,hc.mul _ (inv_pos.mpr F.ratio.property) _ F.ends.unit.property,
    ← mul_assoc,← mul_assoc,mul_comm (χ F.ratio.val),hc.inv F.ratio.property,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
