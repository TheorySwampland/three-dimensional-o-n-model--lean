module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart.Label
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! One chord and one speed bound work on a whole interval of
positive openings and on all sufficiently long histories. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory

variable {p a δ u b U B T N M : ℝ} {S : Finset Sweep.Site → ℝ}

theorem choose (hδ : 0 < δ) (hU : 0 < U) (hB : 0 < B) :
    ∃ p : ℝ, Small p ∧ p ≤ 1/100000 ∧ 160*p ≤ δ ∧ 32*p ≤ U/10 ∧
      p/200 ≤ B ∧ ∀ b ∈ Ico B π, 32*p ≤ tan (b/2)^2/5 := by
  let p := min (1/100000:ℝ) (min (δ/160) (min (U/320) (min B (B^2/640))))
  have hp : 0 < p := by unfold p; positivity
  have hh : p ≤ 1/100000 ∧ p ≤ δ/160 ∧ p ≤ U/320 ∧ p ≤ B ∧ p ≤ B^2/640 := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff,← le_min_iff]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  refine ⟨p,⟨hp,by linarith only [h₁]⟩, h₁,by linarith only [h₂],
    by linarith only [h₃],by linarith only [h₄,hp],?_⟩
  intro b hb
  have h : B/2 ≤ tan (b/2) := (div_le_div_of_nonneg_right hb.1 zero_le_two).trans
    (le_tan (by linarith only [hb.1,hB]) (by linarith only [hb.2]))
  linarith only [h₅,pow_le_pow_left₀ (half_pos hB).le h 2]

private theorem integrate {f : ℝ → ℝ} {K l r : ℝ} (hm : Measurable f)
    (hK : ∀ x, f x ∈ Icc 0 K) : IntegrableOn (fun x => x*f x) (Ioo l r) := by
  have hi : IntegrableOn f (Icc l r) :=
    (integrableOn_const (C := K) measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (hK x).1]; exact (hK x).2)
  exact (hi.continuousOn_mul continuousOn_id isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem weighted_radial (p : ℝ) (j : End) (N : ℝ)
    {f : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (h : ∃ K : ℝ, ∀ κ r, f κ r ∈ Icc 0 K) :
    IntegrableOn (fun r => r*f (ratio p j (r/N)) r)
      (Ioo (N*left p j) (N*right p j)) := by
  obtain ⟨K,hK⟩ := h
  have h' : Measurable (fun r => f (ratio p j (r/N)) r) :=
    hm.comp (((Chart.measurable_ratio p j).comp (measurable_id.div_const N)).prodMk measurable_id)
  exact integrate h' (fun r => hK _ r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
