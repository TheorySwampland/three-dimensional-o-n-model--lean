module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Transfer
import Mathlib.Analysis.Convex.Integral

/-! The surface-cost comparison from continuity/resample.md.
Adapt the packing argument of Infrared.Transfer to an arbitrary
reference law. The estimate only needs continuous cylinder tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (Packing packing)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A boundary-size cost for changing from μ to ν on every cube. -/
def SurfaceBound (ν μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ C : ℝ, ∀ (r : ℕ) (F : SpinConfiguration N → ℝ), Continuous F → (∀ σ, 0 ≤ F σ) →
    DependsOn F (box (r+1) : Set Site) →
    (∫ σ, F σ ∂ν.toMeasure) ≤ Real.exp (C * ((box (r+1) \ box r).card : ℝ)) *
      ∫ σ, F σ ∂μ.toMeasure

theorem SurfaceBound.of_gibbs (hν : IsGibbsState β ν) (hμ : IsGibbsState β μ) :
    SurfaceBound ν μ :=
  ⟨248 * |β|,fun r _ => Infrared.integral_le_of_resamplesWindow r
    (resamplesWindow_of_gibbs hν _) (resamplesWindow_of_gibbs hμ _)⟩

namespace SurfaceBound

variable {D : SpinConfiguration N → ℝ} {V : Finset Site} {b : ℝ}

private theorem packed_jensen (ht : IsTranslationInvariant ν) (hc : Continuous D)
    (hp : ∀ σ, 0 < D σ) {m : ℕ} (a : Fin m → Site) :
    Real.exp (m * ∫ σ, Real.log (D σ) ∂ν.toMeasure) ≤
      ∫ σ, ∏ i, D (shift (a i) σ) ∂ν.toMeasure := by
  let L i σ := Real.log (D (shift (a i) σ))
  have hlog := hc.log (fun σ => (hp σ).ne')
  have hl (i) : Continuous (L i) := hlog.comp (continuous_shift (a i))
  have hh : Continuous (fun σ => ∑ i, L i σ) := continuous_finsetSum _ fun i _ => hl i
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := ν.toMeasure) (f := fun σ => ∑ i, L i σ) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hh.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hh.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he (i) : (∫ σ, L i σ ∂ν.toMeasure) = ∫ σ, Real.log (D σ) ∂ν.toMeasure := by
    unfold L
    rw [← integral_translate (a i) ν hlog,(translationInvariant_iff ν).mp ht]
  rw [integral_finsetSum _ (fun i _ => (hl i).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at hj
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hj
  simpa only [L,Real.exp_sum,Real.exp_log (hp _)] using hj

theorem integral_log_le (hs : SurfaceBound ν μ) (ht : IsTranslationInvariant ν)
    (hc : Continuous D) (hp : ∀ σ, 0 < D σ) (hd : DependsOn D (V : Set Site)) (P : Packing V)
    (hb : 0 < b) (h : ∀ n, (∫ σ, ∏ i, D (shift (P.shift n i) σ) ∂μ.toMeasure) ≤ b ^ P.count n) :
    (∫ σ, Real.log (D σ) ∂ν.toMeasure) ≤ Real.log b := by
  obtain ⟨C,hC⟩ := hs
  have hlim := (P.ratio.const_mul C).add_const (Real.log b)
  rw [mul_zero,zero_add] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  let F (σ : SpinConfiguration N) := ∏ i, D (shift (P.shift n i) σ)
  have hcont : Continuous F := continuous_finsetProd _ fun i _ =>
    hc.comp (continuous_shift (P.shift n i))
  have hn : ∀ σ, 0 ≤ F σ := fun σ => Finset.prod_nonneg fun _ _ => (hp _).le
  obtain ⟨r,hi,ho⟩ := P.cubes n
  have hd' : DependsOn F (box (r+1) : Set Site) := by
    intro σ τ he
    apply Finset.prod_congr rfl
    intro i _
    apply hd
    intro x hx
    apply he
    rw [← ho]
    exact P.inner_subset n (P.window_subset n i ((mem_move _ x).mpr hx))
  have hh := (packed_jensen ht hc hp (P.shift n)).trans
    ((hC r F hcont hn hd').trans (mul_le_mul_of_nonneg_left (h n) (Real.exp_pos _).le))
  have hl := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (pow_pos hb _).ne',
    Real.log_exp,Real.log_pow,← hi,← ho] at hl
  have hn' : (0 : ℝ) < P.count n := Nat.cast_pos.mpr (P.positive n)
  change _ ≤ C * (((P.outer n \ P.inner n).card : ℝ) / P.count n) + Real.log b
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hn']
  linarith only [hl]

theorem integral_le (hs : SurfaceBound ν μ) (ht : IsTranslationInvariant ν)
    (hc : Continuous D) (hp : ∀ σ, 0 ≤ D σ) (hd : DependsOn D (V : Set Site)) (P : Packing V)
    (hb : 0 ≤ b) (h : ∀ n (S : Finset (Fin (P.count n))),
      (∫ σ, ∏ i ∈ S, D (shift (P.shift n i) σ) ∂μ.toMeasure) ≤ b ^ S.card) :
    (∫ σ, D σ ∂ν.toMeasure) ≤ b := by
  apply Infrared.integral_le_of_log_one_add _ D hc hp hb
  intro t ht'
  refine hs.integral_log_le (D := fun σ => 1 + t * D σ) ht
    (continuous_const.add (continuous_const.mul hc))
    (fun σ => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht'.le (hp σ)))
    (fun _ _ he => congrArg (fun d => 1 + t * d) (hd he)) P (by positivity) ?_
  intro n
  simpa only [Fintype.card_fin] using Infrared.integral_prod_one_add_le μ.toMeasure
    (fun i σ => D (shift (P.shift n i) σ)) (fun _ => hc.comp (continuous_shift _)) (h n) ht'.le

end SurfaceBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
