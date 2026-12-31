module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Cost
import Mathlib.Tactic.Linarith

/-! Fatou's lemma is applied to the majorants alone. The functions
on different meshes need not be jointly measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Filter MeasureTheory Real Set
open Latitude (widths belt)
open Loop (patch)
open scoped Topology ENNReal

theorem Bounds.pass {a : ℝ} {b : ℕ → ℝ} {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hb : Tendsto b atTop (𝓝 a)) (h : ∀ᶠ n in atTop, Bounds (b n) (f n))
    (he : ∀ θ ∈ belt, ∀ᵐ r : ℝ ∂volume.restrict widths,
      Tendsto (fun n => f n (θ,r)) atTop (𝓝 (g (θ,r)))) :
    Bounds a g := by
  intro θ hθ
  let μ := volume.restrict widths
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  choose u hu hv hm using fun i => hN (i+N) (Nat.le_add_left _ _) θ hθ
  let V (i : ℕ) (r : ℝ) := ENNReal.ofReal (u i r)
  have hV (i : ℕ) : AEMeasurable (V i) μ :=
    (hu i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let L (r : ℝ) := liminf (fun i => V i r) atTop
  have hL : AEMeasurable L μ := AEMeasurable.liminf hV
  have hi : (∫⁻ r, L r ∂μ) ≤ ENNReal.ofReal a := by
    refine (lintegral_liminf_le' (μ := μ) (u := atTop) hV).trans ?_
    refine le_trans (b := liminf (fun i : ℕ => ENNReal.ofReal (b (i+N))) atTop) ?_
      (ENNReal.tendsto_ofReal (hb.comp (tendsto_add_atTop_nat N))).liminf_eq.le
    refine liminf_le_liminf (.of_forall fun i => ?_)
    have hh : 0 ≤ᵐ[μ] u i := (hm i).mono fun _ hr => (abs_nonneg _).trans hr
    exact (ofReal_integral_eq_lintegral_ofReal (hu i) hh).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hv i))
  have hf := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have ht := ae_lt_top' hL hf
  refine ⟨fun r => (L r).toReal,integrable_toReal_of_lintegral_ne_top hL hf,?_,?_⟩
  · change (∫ r, (L r).toReal ∂μ) ≤ a
    rw [integral_toReal hL ht]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq (ENNReal.toReal_ofReal ha)
  filter_upwards [ae_all_iff.mpr hm,ht,he θ hθ] with r hr hs hx
  have hl : ENNReal.ofReal |g (θ,r)| ≤ L r := by
    have hh := ENNReal.tendsto_ofReal (hx.abs.comp (tendsto_add_atTop_nat N))
    exact hh.liminf_eq.symm.le.trans (liminf_le_liminf
      (.of_forall fun i => ENNReal.ofReal_le_ofReal (hr i)))
  exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.le.trans (ENNReal.toReal_mono hs.ne hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
