module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Strip

/-! Moving a whole strip in a bounded moment by the same common translation at every label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Table.Smooth (coefficient)
open Source (gain)

variable {q : ℕ}

/-- The reproduction formula with one factor per center. -/
theorem Strip.regenerate (h : Strip x D U r g) (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : Reads D x r X B) (hq : 0 < q) (hK : 0 < K) (hg : 0 < g) :
    |moment ν D X - ∑ l ∈ range K, coefficient q K l *
        moment ν D (translate U (step q l • ray) X)| ≤
      (1 + 2 * (K:ℝ)) * (gain * ((4 * q * K^2 : ℕ):ℝ) / g) ^ K * ∏ j ∈ D, B j := by
  obtain ⟨n,hn,a,b,hab,L,H,hLH,hout,hu,hl,hh⟩ := h.sides
  have hL : L ⊆ D := (subset_union_left.trans hout.subset).trans sdiff_subset
  have hH : H ⊆ D := (subset_union_right.trans hout.subset).trans sdiff_subset
  let P := fun A : Finset ι => fun σ => ∏ i ∈ A, X i σ
  have he (z : Site) :
      translated ν (P L) (P U) (P H) z = moment ν D (translate U z X) := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    beta_reduce
    rw [translate_prod h.1, ← hout, prod_union hLH]
    unfold P
    ring
  have h₁ := Mirror.regenerate hr (hn.steep hr) hab (hX.measurable h.1) (hX.depends h.1 hu)
    (hX.abs_le h.1) (hX.measurable hL) (hX.depends hL hl) (hX.abs_le hL) (hX.measurable hH)
    (hX.depends hH hh) (hX.abs_le hH) hg hq hK
  change |translated ν (P L) (P U) (P H) 0 - ∑ l ∈ range K, coefficient q K l *
    translated ν (P L) (P U) (P H) (step q l • ray)| ≤ _ at h₁
  rw [← prod_union hLH, hout, mul_comm (∏ i ∈ U, B i), prod_sdiff h.1] at h₁
  simpa only [he, translate_zero] using h₁

/-- A bound of size `A` at every translated configuration implies the bound below at
the original positions. -/
theorem Strip.bound (h : Strip x D U r g) (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : Reads D x r X B) (hq : 0 < q) (hK : 0 < K) (hg : 0 < g) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ l ∈ range K, |moment ν D (translate U (step q l • ray) X)| ≤ A * ∏ j ∈ D, B j) :
    |moment ν D X| ≤ ((1 + 2 * (K:ℝ)) * (gain * ((4 * q * K^2 : ℕ):ℝ) / g) ^ K +
      2 * K * A) * ∏ j ∈ D, B j := by
  have he := h.regenerate hr hX hq hK hg
  rw [add_mul, mul_assoc (2 * (K:ℝ))]
  simpa only [translate_zero] using regenerate_bound
    (f := fun z => moment ν D (translate U z X)) hq (mul_nonneg hA hX.prod_nonneg)
    (by simpa only [translate_zero] using he) ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
