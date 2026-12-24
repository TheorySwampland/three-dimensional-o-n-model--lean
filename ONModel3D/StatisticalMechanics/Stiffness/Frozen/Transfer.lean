module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Compare
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product bounds of the periodic laws pass to every stationary Gibbs state of
the same field. The surface factor of a cube is negligible for a large number
of packed translates. This gives Gaussian domination on the range of the
lattice Laplacian, continuity/scalar-variance/signal.md (4) and field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

open Infrared
open XY.Current (Packing packing)

variable {D : SpinConfiguration N → ℝ} {V : Finset Site} {b : ℝ}

/-- The periodic state of the dyadic torus in the field. -/
def dyadicState (β : ℝ) (e : Spin N) (H : ℝ) (k : ℕ) : ProbabilityMeasure (SpinConfiguration N) :=
  periodLaw (dyadicProjection k) (fieldTorus β (dyadicProjection k) e H)

private theorem packed_jensen (ht : IsTranslationInvariant ν) (hc : Continuous D)
    (hp : ∀ σ, 0 < D σ) {m : ℕ} (a : Fin m → Site) :
    Real.exp (m * ∫ σ, Real.log (D σ) ∂ν.toMeasure) ≤
      ∫ σ, ∏ i, D (shift (a i) σ) ∂ν.toMeasure := by
  let L (i : Fin m) (σ : SpinConfiguration N) := Real.log (D (shift (a i) σ))
  have hlog := hc.log (fun σ => (hp σ).ne')
  have hl (i) : Continuous (L i) := hlog.comp (continuous_shift (a i))
  have hh : Continuous (fun σ => ∑ i, L i σ) := continuous_finsetSum _ fun i _ => hl i
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := ν.toMeasure) (f := fun σ => ∑ i, L i σ) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hh.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hh.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he (i) : (∫ σ, L i σ ∂ν.toMeasure) = ∫ σ, Real.log (D σ) ∂ν.toMeasure := by
    unfold L
    rw [← integral_translate (a i) ν hlog, (translationInvariant_iff ν).mp ht]
  rw [integral_finsetSum _ (fun i _ => (hl i).integrable_of_hasCompactSupport
    (.of_compactSpace _))] at hj
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hj
  simpa only [L, Real.exp_sum, Real.exp_log (hp _)] using hj

theorem integral_log_le_dyadic (ht : IsTranslationInvariant ν) (hg : IsFieldGibbs β e H ν)
    (hc : Continuous D) (hp : ∀ σ, 0 < D σ) (hd : DependsOn D (V : Set Site)) (P : Packing V)
    (hb : 0 < b) (h : ∀ n, ∀ᶠ k in atTop,
      (∫ σ, ∏ i, D (shift (P.shift n i) σ) ∂(dyadicState β e H k).toMeasure) ≤ b ^ P.count n) :
    (∫ σ, Real.log (D σ) ∂ν.toMeasure) ≤ Real.log b := by
  have hlim := (P.ratio.const_mul (248 * |β|)).add_const (Real.log b)
  rw [mul_zero, zero_add] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  let F (σ : SpinConfiguration N) := ∏ i, D (shift (P.shift n i) σ)
  have hcont : Continuous F := continuous_finsetProd _ fun i _ =>
    hc.comp (continuous_shift (P.shift n i))
  have hn : ∀ σ, 0 ≤ F σ := fun σ => Finset.prod_nonneg fun _ _ => (hp _).le
  obtain ⟨r, hi, ho⟩ := P.cubes n
  have hd' : DependsOn F (box (r+1) : Set Site) := by
    intro σ τ he
    refine Finset.prod_congr rfl fun i _ => hd fun x hx => he _ ?_
    rw [← ho]
    exact P.inner_subset n (P.window_subset n i ((mem_move _ x).mpr hx))
  obtain ⟨k, hk, hb'⟩ := ((eventually_injOn_dyadic (neighborhood (box (r+1)))).and (h n)).exists
  have hh := (packed_jensen ht hc hp (P.shift n)).trans
    ((integral_le_period hg r hk hcont hn hd').trans
      (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le))
  have hl := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (pow_pos hb _).ne',
    Real.log_exp, Real.log_pow, ← hi, ← ho] at hl
  have hn' : (0 : ℝ) < P.count n := Nat.cast_pos.mpr (P.positive n)
  change _ ≤ 248 * |β| * (((P.outer n \ P.inner n).card : ℝ) / P.count n) + Real.log b
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hn']
  linarith only [hl]

theorem integral_le_dyadic (ht : IsTranslationInvariant ν) (hg : IsFieldGibbs β e H ν)
    (hc : Continuous D) (hp : ∀ σ, 0 ≤ D σ) (hd : DependsOn D (V : Set Site)) (P : Packing V)
    (hb : 0 ≤ b) (h : ∀ n (S : Finset (Fin (P.count n))), ∀ᶠ k in atTop,
      (∫ σ, ∏ i ∈ S, D (shift (P.shift n i) σ) ∂(dyadicState β e H k).toMeasure) ≤ b ^ S.card) :
    (∫ σ, D σ ∂ν.toMeasure) ≤ b := by
  apply integral_le_of_log_one_add _ D hc hp hb
  intro t ht'
  refine integral_log_le_dyadic (D := fun σ => 1 + t * D σ) ht hg
    (continuous_const.add (continuous_const.mul hc))
    (fun σ => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht'.le (hp σ)))
    (fun _ _ he => congrArg (fun d => 1 + t * d) (hd he)) P (by positivity) ?_
  intro n
  filter_upwards [eventually_all.mpr (h n)] with k hk
  simpa only [Fintype.card_fin] using
    integral_prod_one_add_le (dyadicState β e H k).toMeasure
      (fun i σ => D (shift (P.shift n i) σ)) (fun _ => hc.comp (continuous_shift _)) hk ht'.le

theorem dyadic_exponential_bound (hβ : 0 < β) (e : Spin N) (H : ℝ) (g : Source N) (t : ℝ) :
    ∀ᶠ k in atTop, (∫ σ, Real.exp (t * couple (laplace g) σ) ∂(dyadicState β e H k).toMeasure) ≤
      Real.exp (t^2 * (cost g / β) / 2) := by
  filter_upwards [eventually_injOn_dyadic (g.support ∪ (laplace g).support)] with k hk
  rw [dyadicState, integral_periodLaw _ _ (F := fun σ => Real.exp (t * couple (laplace g) σ))
    (continuous_const.mul (continuous_couple _)).rexp, integral_fieldTorus,
    ← period_energy_eq_cost_of_injOn g hk]
  simp only [couple_laplace_period]
  exact periodMean_pairing_le hβ e H _ t

/-- Gaussian domination for a stationary Gibbs state of a homogeneous field. -/
theorem laplace_exponential_le (ht : IsTranslationInvariant ν) (hg : IsFieldGibbs β e H ν)
    (hβ : 0 < β) (g : Source N) (t : ℝ) :
    (∫ σ, Real.exp (t * couple (laplace g) σ) ∂ν.toMeasure) ≤ Real.exp (t^2 * (cost g / β) / 2) := by
  let P := packing (Infrared.window g)
  refine integral_le_dyadic ht hg (continuous_const.mul (continuous_couple _)).rexp
    (fun _ => (Real.exp_pos _).le) ?_ P (Real.exp_pos _).le fun n S => ?_
  · intro σ τ h
    exact congrArg (fun z => Real.exp (t * z))
      (((couple_dependsOn (laplace g)).mono (Finset.coe_subset.mpr Finset.subset_union_right)) h)
  · filter_upwards [dyadic_exponential_bound hβ e H (∑ i ∈ S, relocate (P.shift n i) g) t]
      with k hk
    rw [cost_sum_relocate g (P.shift n) (P.disjoint n) S, map_sum] at hk
    simp only [couple_sum, laplace_relocate, couple_relocate, Finset.mul_sum, Real.exp_sum] at hk
    refine hk.trans_eq ?_
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
