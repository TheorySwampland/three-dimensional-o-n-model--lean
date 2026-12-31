module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Estimate
public import Mathlib.Tactic.Positivity

/-! A summable modulus along the grid implies continuity and controls the replacement by grid values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Local.Grid (selected tile point cover step)
open scoped Topology Classical symmDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point 2)} {a b C : ℝ}


open Local.Grid
open Stress.Fixed.Construction.Mesh.Root

variable {f : Point 2 → E} {ε : ℕ → ℝ}

omit [NormedSpace ℝ E] in
theorem modulus (hb : 1 < b) (he : Summable ε)
    (hf : ∀ᶠ n in atTop, ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ (b^n)⁻¹ → ‖f y - f z‖ ≤ ε n) :
    ContinuousOn f S := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun δ hδ => ?_
  obtain ⟨n,hn,hd⟩ := (hf.and (he.tendsto_atTop_zero.eventually (gt_mem_nhds hδ))).exists
  have h₀ := zero_lt_one.trans hb
  refine ⟨(b^n)⁻¹,by positivity,fun y hy h => ?_⟩
  rw [dist_eq_norm] at h ⊢
  exact (hn y hy x hx h.le).trans_lt hd

omit [NormedSpace ℝ E] in
theorem integrable (h : Regular S) (hc : ContinuousOn f S) (hf : ∀ y ∈ S, ‖f y‖ ≤ C) :
    IntegrableOn f S :=
  (integrableOn_const (C := C) h.bounded.measure_lt_top.ne).mono'
    (hc.aestronglyMeasurable h.measurable) (ae_restrict_of_forall_mem h.measurable hf)

theorem estimate [CompleteSpace E] (h : Regular S) (ha : 0 < a)
    (hs : IntegrableOn f S) (hf : ∀ y ∈ S, ‖f y‖ ≤ C)
    {e : ℝ} (he : 0 ≤ e) (ho : ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ a → ‖f y - f z‖ ≤ e) :
    ‖(∑ i ∈ selected a S, (a^3) • f (point a i)) - ∫ x in S, f x‖ ≤
      volume.real (cover a S ∆ S) * C + volume.real S * e := by
  have hm := cover_measurable a S
  have hd := hm.symmDiff h.measurable
  have hh : volume (cover a S ∆ S) ≠ ⊤ :=
    ne_top_of_le_ne_top ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (cover_finite ha),
        h.bounded.measure_lt_top⟩)).ne (measure_mono symmDiff_subset_union)
  have ht := step_integrable (S := S) ha (fun i => f (point a i))
  have hi := (integrableOn_const (C := C) hh).integrable_indicator hd
  have hj := (integrableOn_const (μ := volume) (C := e) h.bounded.measure_lt_top.ne).integrable_indicator h.measurable
  rw [← step_integral ha (fun i => f (point a i)),← integral_indicator hm,
    ← integral_indicator h.measurable,
    ← integral_sub (ht.integrable_indicator hm) (hs.integrable_indicator h.measurable),
    ← smul_eq_mul,← smul_eq_mul,← setIntegral_const,← setIntegral_const,
    ← integral_indicator hd,← integral_indicator h.measurable,← integral_add hi hj]
  refine norm_integral_le_of_norm_le (hi.add hj) (.of_forall fun x => ?_)
  by_cases hx : x ∈ cover a S
  · have hp := (mem_cover h.bounded ha).mp hx
    by_cases hy : x ∈ S
    · have hd' := distance ha (x := x) (mem_tile.mpr rfl)
      rw [norm_sub_rev] at hd'
      simpa [hx,hy,mem_symmDiff,step] using ho _ hp x hy hd'
    · simpa [hx,hy,mem_symmDiff,step] using hf _ hp
  · by_cases hy : x ∈ S
    · simpa [hx,hy,mem_symmDiff] using (hf x hy).trans (le_add_of_nonneg_right he)
    · simp [hx,hy,mem_symmDiff]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
