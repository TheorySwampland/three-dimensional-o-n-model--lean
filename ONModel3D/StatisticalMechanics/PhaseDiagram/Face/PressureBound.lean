module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Seam

/-! Lower bound for the ordinary torus pressure increment used in
continuity/periodic.md, lines 40–56, and continuity/face.md. We take
the empty family in Critical.Activation.compare_batch and keep the
actual field partition ratio before the convexity bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Activation
open QuantumFieldTheory.SpinField.Critical.Tail.Layer
  (halfSide radius double_halfSide injective_chart)

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem IsMaximal.le_log_fieldFactor (hm : IsMaximal β e μ)
    {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T} {h : ℝ}
    (r : ℕ) (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site)) (hh : 0 < h) :
    h * (box (r+1)).card * spontaneousMagnetization N β ≤
      248 * |β| * ((box (r+1) \ box r).card : ℝ) +
      h * ((Fintype.card T : ℝ) - (box (r+1)).card) + Real.log (fieldFactor β q e h) := by
  let Λ := box (r+1)
  let p : Fin 0 → Slot e e := Fin.elim0
  let b : Site → Fin 0 → Bool := fun _ => Fin.elim0
  have hb (σ : SpinConfiguration N) :
      h * resample β Λ (patch e Λ) σ ≤ 248 * |β| * ((Λ \ box r).card : ℝ) +
        h * ((Fintype.card T : ℝ) - Λ.card) + Real.log (fieldFactor β q e h) := by
    have hn (τ : SpinConfiguration N) : 0 ≤ tiltedBatch Λ ∅ e p b 0 h τ :=
      mul_nonneg (batch_nonneg _ _ _ le_rfl _) (Real.exp_pos _).le
    have hu := Infrared.integral_le_of_resamplesWindow r (update_resamples β Λ σ)
      (torus_resamples β N hi) (continuous_tiltedBatch _ _ _ _ _ _ _) hn
      (depends_tiltedBatch _ _ _ _ _ _ _ (by simp))
    have he := tiltedBatch_le_field (β := β) e (hi.mono (subset_neighborhood _))
      ∅ p b (le_refl 0) hh.le
    have hj := lower_tiltedBatch Λ ∅ e p b β σ (le_refl 0) h
    have ha := hj.trans (hu.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_add,Real.exp_log (fieldFactor_pos _ _ _ _),
      mul_assoc]
    simpa [batch] using ha
  have hc := (continuous_resample β Λ (patch e Λ)).const_mul h
  have he := integral_mono (μ := μ.toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _) hb
  rw [integral_const_mul,integral_patch e Λ hm.coordinate hm.stationary hm.gibbs,
    integral_const,probReal_univ,one_smul,← mul_assoc] at he
  exact he

private theorem dyadic_pressure_area {r L : ℕ} (hL : L = 2*r+6) :
    ((box (r+1) \ box r).card : ℝ) ≤ 6 * (L:ℝ)^2 ∧
      (L:ℝ)^3 - (box (r+1)).card ≤ 9 * (L:ℝ)^2 := by
  rw [Finset.card_sdiff_of_subset (Pressure.box_succ _),
    Nat.cast_sub (Finset.card_le_card (Pressure.box_succ _)),
    Pressure.box_card, Pressure.box_card, hL]
  push_cast
  constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) r]

theorem IsMaximal.le_log_fieldFactor_dyadic (hm : IsMaximal β e μ)
    {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : 0 < h) (hle : h ≤ 1) :
    h * (↑(2^(k+2) : ℕ) : ℝ)^3 * spontaneousMagnetization N β ≤
      Real.log (fieldFactor β (dyadicProjection k) e h) +
        (1488 * |β| + 18) * (↑(2^(k+2) : ℕ) : ℝ)^2 := by
  have hk' : 3 ≤ halfSide k := by
    exact le_trans (by decide : 3 ≤ (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k+1))
  have hL : (2:ℕ)^(k+2) = 2 * radius k + 6 := by
    rw [double_halfSide,radius]
    omega
  have hv : (Fintype.card (DyadicTorus k) : ℝ) = (↑(2^(k+2) : ℕ) : ℝ)^3 := by
    change (Fintype.card (Fin 3 → ZMod (2^(k+2))) : ℝ) = _
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow]
  have hb := hm.le_log_fieldFactor (radius k) (injective_chart hk') hh
  rw [hv] at hb
  obtain ⟨hs,hc⟩ := dyadic_pressure_area hL
  have hs' := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 248 * |β|)
  have hc' := (mul_le_mul_of_nonneg_left hc hh.le).trans
    (mul_le_of_le_one_left (by positivity) hle)
  have hz := spontaneousMagnetization_mem_Icc N β
  have hd := (mul_le_mul_of_nonneg_right hc' hz.1).trans
    (mul_le_of_le_one_right (by positivity) hz.2)
  linarith only [hb,hs',hc',hd]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
