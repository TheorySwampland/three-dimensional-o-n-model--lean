module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

/-! The mass of four fixed positive labels in the outer window `U + t W` is a polynomial in `t`
with real roots. Hence its last coefficient is controlled by the first three ones,
replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Finset Filter
open MeasureTheory (ProbabilityMeasure integral_congr_ae)
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (Axis signal causal partition prior splits_iff_complex_roots)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product Graph.Source
open Backward (average_series labels_power)

section Finite

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {L : List (I → ℝ)} {U W : I → ℝ}

/-- The coefficients of the mass of four labels in the window `U + t W`. -/
def part (u v : E → I) (J : E → ℝ) (i j : Fin N) (L : List (I → ℝ)) (U W : I → ℝ) (n : ℕ) : ℝ :=
  table u v J i j L (Multiset.replicate n W + Multiset.replicate (4 - n) U) /
    ((4 - n).factorial * n.factorial)

theorem inner_series (hij : i ≠ j) (hL : L.length = 4) (n : ℕ) (c : ℂ) :
    average u v J (fun σ => labels i j L (Multiset.replicate n W) σ *
      Complex.exp (c * conj (value i j U σ))) =
        if n < 5 then c ^ (4 - n) / (4 - n).factorial *
          (table u v J i j L (Multiset.replicate n W + Multiset.replicate (4 - n) U) : ℂ) else 0 := by
  have hc := continuous_labels (I := I) i j (L : Multiset (I → ℝ)) (Multiset.replicate n W)
  have hl (k : ℕ) (σ : I → Spin N) : labels i j L (Multiset.replicate n W) σ * conj (value i j U σ) ^ k =
      labels i j L (Multiset.replicate n W + Multiset.replicate k U) σ := by
    simp only [labels, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
    ring
  have h0 (k : ℕ) (hk : n + k ≠ 4) :
      average u v J (fun σ => labels i j L (Multiset.replicate n W) σ * conj (value i j U σ) ^ k) = 0 := by
    simp only [hl]
    have h1 := average_labels (u := u) (v := v) (J := J) hij (L : Multiset (I → ℝ))
      (Multiset.replicate n W + Multiset.replicate k U)
    rw [table_zero hij (by simp [hL]; omega), Complex.ofReal_zero] at h1
    exact h1
  split_ifs with hn
  · rw [average_series hc U c {4 - n} fun k hk => h0 k (by simp at hk; omega), sum_singleton]
    simp only [hl]
    rw [average_labels hij]
  · rw [average_series hc U c ∅ fun k _ => h0 k (by omega), sum_empty]

theorem source_quartic (hij : i ≠ j) (hL : L.length = 4) (t : ℂ) :
    source (exchange u v J) i [] (rays i j L []) (ray i j (-1) U) (ray i j 1 0) 0 (ray i j (-1) W) t =
      partition (exchange (N := N) u v J) * Polynomial.aeval t (quartic (part u v J i j L U W)) := by
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  let F (σ : I → Spin N) : ℂ := labels i j L 0 σ * Complex.exp (-Complex.I * conj (value i j U σ))
  have hF : Continuous F := (continuous_labels i j _ _).mul (continuous_const.mul
    (Complex.continuous_conj.comp (continuous_value i j U))).cexp
  have hI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hI4 : (-Complex.I) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI]; norm_num
  have h1 : source (exchange u v J) i [] (rays i j L []) (ray i j (-1) U) (ray i j 1 0) 0
      (ray i j (-1) W) t = partition (exchange (N := N) u v J) *
        average u v J (fun σ => F σ * Complex.exp (-Complex.I * t * conj (value i j W σ))) := by
    rw [average, mul_div_cancel₀ _ hZ, source]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have ht := tags_rays hij L [] σ
    rw [List.length_nil, add_zero, hL, hI4, one_mul] at ht
    simp only [Graph.Source.weight, slopes, List.map_nil, List.prod_nil, mul_one, zero_mul, add_zero,
      one_mul, signal_minus hij, ht, F, Multiset.coe_nil]
    rw [show t * (-Complex.I * conj (value i j W σ)) = -Complex.I * t * conj (value i j W σ) by ring]
    ring
  have hn (n : ℕ) : average u v J (fun σ => F σ * conj (value i j W σ) ^ n) =
      if n < 5 then (-Complex.I) ^ (4 - n) / (4 - n).factorial *
        (table u v J i j L (Multiset.replicate n W + Multiset.replicate (4 - n) U) : ℂ) else 0 := by
    rw [← inner_series hij hL]
    congr 1
    funext σ
    rw [← labels_power]
    ring
  rw [h1, average_series hF W _ (range 5) fun n h => by
    rw [hn, ite_eq_right (by simpa using h)]]
  congr 1
  rw [quartic, map_sum]
  refine sum_congr rfl fun n h => ?_
  have h5 := mem_range.mp h
  rw [hn, ite_eq_left h5, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap, part, mul_pow]
  have e : (-Complex.I) ^ n * (-Complex.I) ^ (4 - n) = 1 := by
    rw [← pow_add, show n + (4 - n) = 4 by omega, hI4]
  push_cast
  linear_combination (t ^ n / n.factorial * ((table u v J i j L (Multiset.replicate n W +
    Multiset.replicate (4 - n) U) : ℂ) / (4 - n).factorial)) * e

theorem quartic_splits [Nonempty I] (hJ : ∀ e, 0 ≤ J e) (hij : i ≠ j) (hL : L.length = 4)
    (hP : ∀ f ∈ L, 0 ≤ f) (hW : 0 ≤ W) : (quartic (part u v J i j L U W)).Splits := by
  set M := quartic (part u v J i j L U W)
  by_cases hM : M = 0
  · rw [hM]; exact Polynomial.Splits.zero
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, M.eval r ≠ 0 := by
    by_contra! hn
    exact hM (Polynomial.funext fun r => by rw [hn r, Polynomial.eval_zero])
  have hup (t : ℂ) (ht : 0 < t.im) : Polynomial.aeval t M ≠ 0 := by
    have hv := source_ne_zero (admits_exchange (N := N) i u v hJ) (l := []) (k := rays i j L [])
      (v := ray i j (-1) U) (w := ray i j 1 0) (e := ray i j (-1) W) (y := 0) (s := (r : ℂ))
      (by simp [ray]) (ray_causal hij le_rfl (by simp)) (ray_causal hij hW (by simp)) (by simp)
      (rays_causal hij hP (by simp)) (Or.inr rfl) (by
        rw [source_quartic hij hL]
        refine mul_ne_zero hZ ?_
        have := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r M
        rw [Complex.coe_algebraMap] at this
        rw [this]
        exact Complex.ofReal_ne_zero.mpr hr) ht
    rw [source_quartic hij hL] at hv
    exact right_ne_zero_of_mul hv
  refine (splits_iff_complex_roots hM).mpr fun z hz => ?_
  by_contra hi
  rcases lt_or_gt_of_ne hi with h | h
  · refine hup (conj z) (by simpa using h) ?_
    rw [Polynomial.aeval_conj, hz, map_zero]
  · exact hup z h hz

end Finite

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
