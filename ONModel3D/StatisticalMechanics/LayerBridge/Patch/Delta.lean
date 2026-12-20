module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Shift
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Readout
import Mathlib.Topology.Order.MonotoneConvergence

/-! The averaged interior error of os/vector/patch.md, lines 32–35.
The comparison at infinity is the infimum of the centered box means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (pr continuous_pr)
open scoped Topology

variable {N : ℕ+} (i j : Fin N) {D Λ : Finset Site} {β : ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration N)} {s : ℕ}

theorem continuous_bias_pr (β : ℝ) (D : Finset Site) (x : ↥D) :
    Continuous (fun σ => bias β D (Amplitude.length (pr i j σ)) x) :=
  (continuous_bias β D x).comp ((Amplitude.continuous_length i j).comp (continuous_pr i j))

theorem integral_bias_mono (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N))
    (g : D ⊆ Λ) (x : ↥D) :
    (∫ σ, bias β Λ (Amplitude.length (pr i j σ)) ⟨x.val, g x.property⟩ ∂μ.toMeasure) ≤
      ∫ σ, bias β D (Amplitude.length (pr i j σ)) x ∂μ.toMeasure :=
  integral_mono ((continuous_bias_pr i j β Λ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_bias_pr i j β D x).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun σ => bias_mono g hβ (Amplitude.length_nonneg (pr i j σ)) x

def originBias (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (s : ℕ) : ℝ :=
  ∫ σ, bias β (box s) (Amplitude.length (pr i j σ))
    ⟨0, by simp [Pressure.box_mem_iff]⟩ ∂μ.toMeasure

def delta (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (s : ℕ) : ℝ :=
  originBias i j β μ s - ⨅ r, originBias i j β μ r

private theorem originBias_bdd (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    BddBelow (Set.range (originBias i j β μ)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨s, rfl⟩
  suffices |originBias i j β μ s| ≤ 1 from (abs_le.mp this).1
  rw [originBias, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun σ => by
    rw [Real.norm_eq_abs]
    exact abs_bias _ _ _ _)).trans_eq (by simp)

theorem delta_nonneg (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (s : ℕ) :
    0 ≤ delta i j β μ s :=
  sub_nonneg.mpr (ciInf_le (originBias_bdd i j β μ) s)

theorem tendsto_delta (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Tendsto (delta i j β μ) atTop (𝓝 0) := by
  have hm : Antitone (originBias i j β μ) := by
    intro s t hst
    have hbox : Monotone box := monotone_nat_of_le_succ Pressure.box_succ
    exact integral_bias_mono i j hβ μ (hbox hst) ⟨0, by simp [Pressure.box_mem_iff]⟩
  have ht := tendsto_atTop_ciInf hm (originBias_bdd i j β μ)
  unfold delta
  simpa only [sub_self] using ht.sub_const (⨅ r, originBias i j β μ r)

theorem integral_bias_cell (β : ℝ) (ht : IsTranslationInvariant μ) (s : ℕ) (a : Site) :
    (∫ σ, bias β (cell s a) (Amplitude.length (pr i j σ))
      ⟨a, self_mem_cell s a⟩ ∂μ.toMeasure) = originBias i j β μ s := by
  let o : ↥(box s) := ⟨0, by simp [Pressure.box_mem_iff]⟩
  have hi := integral_translate a μ (continuous_bias_pr i j β (box s) o)
  rw [(translationInvariant_iff _).mp ht] at hi
  refine Eq.trans ?_ hi.symm
  apply integral_congr_ae
  filter_upwards with σ
  have he := bias_move β (box s) (Amplitude.length (pr i j σ)) o a
  have hx : (⟨a, self_mem_cell s a⟩ : ↥(cell s a)) =
      ⟨a + o.val, (mem_move a o.val).mpr o.property⟩ := Subtype.ext (add_zero a).symm
  rw [hx]
  exact he

theorem integral_bias_sub_le (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (g : D ⊆ Λ) (x : ↥D) (hs : cell s x.val ⊆ D) :
    (∫ σ, bias β D (Amplitude.length (pr i j σ)) x -
      bias β Λ (Amplitude.length (pr i j σ)) ⟨x.val, g x.property⟩ ∂μ.toMeasure) ≤
      delta i j β μ s := by
  obtain ⟨r, hr⟩ := (eventually_subset_box (move (-x.val) Λ)).exists
  have hΛ : Λ ⊆ cell r x.val := by
    intro y hy
    simpa only [cell, add_neg_cancel_left] using
      (mem_move x.val (-x.val + y)).mpr (hr ((mem_move (-x.val) y).mpr hy))
  rw [integral_sub
    ((continuous_bias_pr i j β D x).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_bias_pr i j β Λ ⟨x.val, g x.property⟩).integrable_of_hasCompactSupport
      (.of_compactSpace _)), delta]
  refine sub_le_sub ?_ ((ciInf_le (originBias_bdd i j β μ) r).trans ?_)
  · rw [← integral_bias_cell i j β ht s x.val]
    exact integral_bias_mono i j hβ μ hs ⟨x.val, self_mem_cell s x.val⟩
  · rw [← integral_bias_cell i j β ht r x.val]
    exact integral_bias_mono i j hβ μ hΛ ⟨x.val, g x.property⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
