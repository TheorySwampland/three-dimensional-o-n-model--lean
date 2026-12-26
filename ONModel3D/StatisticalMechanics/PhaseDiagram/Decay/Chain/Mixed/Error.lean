module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Price

/-! Bounds on the inner and outer errors in the Green expansion. A magnetic leg is
charged an inverse square root of its nearest distance and a tensor is charged at most
the power 5/4. The mass of the inner error is quadratic in the cutoff radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {p : Fin n → Space} {u : Space} {r : ℝ}

open Metric

/-- The two errors needed in the harmonic expansion at separated sites. -/
structure Errors (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin N → ℝ) (W : ℕ → List (Label N)) (p : Fin n → Space) (u : Space) (r : ℝ) : Prop where
  inner : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ (e : ℝ) (L : ℕ), 0 < e → e ≤ 1 → 6 * e ≤ r →
    ∀ᶠ R in atTop, |test i j ν f W L R (remnant (r/2) (4*e) u (p k))| ≤ C * e ^ (1/4 : ℝ)
  outer : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (L : ℕ), 2 ≤ M → 8 * r ≤ M →
    2 * ‖p‖ ≤ M → 2 * (‖u‖ + r) ≤ M →
    ∀ᶠ R in atTop, |test i j ν f W L R (far (r/2) M u)| ≤ C * (M / 8) ^ (-(1/2) : ℝ)

theorem price_small (b : Bool) {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    e ^ 2 * rate (5/4) false e * rate (5/4) b e ≤ e ^ (1/4 : ℝ) := by
  cases b
  · simp only [rate,Bool.false_eq_true,ite_false]
    rw [← Real.rpow_natCast,← Real.rpow_add he,← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by norm_num)
  · simp only [rate,Bool.false_eq_true,ite_false,ite_true,min_eq_left he']
    rw [← Real.rpow_natCast,← Real.rpow_add he,← Real.rpow_add he]
    norm_num

theorem Context.errors (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hb : (doubles b).card ≤ 2) (hr : 0 < r)
    (hp : ∀ k l, k ≠ l → 4 * r < ‖p k - p l‖) (hu : ∀ k, 4 * r < ‖u - p k‖) :
    Errors i j ν f (position b g p) p u r := by
  obtain ⟨C,hC,h1⟩ := H.test_price hf hg hb p
  obtain ⟨K,hK,h2,h3⟩ := exists_window_bound
  have hδ : 0 < r / 2 := half_pos hr
  constructor
  · intro k
    let A : ℝ := 27 * 6 ^ 3 * (K / (r ^ 2 * 4))
    let B := ∏ l ∈ Finset.univ.erase k, rate (5/4) (b l) (r / 2)
    have hA : 0 < A := by positivity
    have hB : 0 < B := Finset.prod_pos fun _ _ => rate_pos _ _ hδ
    refine ⟨A * C * B,by positivity,fun e L he he1 he' => ?_⟩
    have h4 : ∀ x, ‖x - p k‖ ≤ 3 / 2 * (4 * e) → r ≤ ‖x - u‖ := fun x hx => by
      have h5 := norm_sub_le_norm_sub_add_norm_sub u x (p k)
      rw [norm_sub_rev u x] at h5
      linarith [hu k]
    let φ := remnant (r / 2) (4 * e) u (p k)
    have hh (y) (hy : y ∈ tsupport φ) : 4 * e ≤ ‖y - p k‖ ∧ ‖y - p k‖ ≤ 6 * e := by
      have h5 := near_region hδ (by positivity) (by linarith) h4 hy
      exact ⟨h5.1,by linarith [h5.2]⟩
    let t (l : Fin n) := if l = k then e else r / 2
    have ht (l) : 0 < t l := by unfold t; split_ifs <;> positivity
    have hsep (a d) (had : a ≠ d) : 4 * t a ≤ ‖p a - p d‖ := by
      unfold t
      split_ifs <;> linarith [hp a d had]
    have hφ (l) (y) (hy : y ∈ tsupport φ) : 4 * t l ≤ ‖y - p l‖ ∧ 4 * e ≤ ‖y - p l‖ := by
      by_cases hl : l = k
      · simpa only [t,hl,ite_true,and_self] using (hh y hy).1
      · have h5 := norm_sub_le_norm_sub_add_norm_sub (p k) y (p l)
        rw [norm_sub_rev (p k) y] at h5
        simp only [t,hl,ite_false]
        constructor <;> linarith [(hh y hy).2,hp k l (Ne.symm hl)]
    filter_upwards [h1 t e ht he hsep,(tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 6 * e)).eventually_ge_atTop 1] with R h5 h6
    have hw : ((sample R L φ).sum fun _ r => |r|) ≤ A * e ^ 2 := by
      refine (weight_ball (L := L) (c := p k) (r := 6 * e) (K := K / (r ^ 2 * (4 * e)))
        (f := φ) (fun y hy => mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hh y hy).2))
        (fun y => h2 _ _ _ _ _ y hδ (by positivity) (by linarith) h4)
          (by positivity) h6 true).trans_eq ?_
      unfold A
      field_simp
    have ht' : ∏ l, rate (5/4) (b l) (t l) = rate (5/4) (b k) e * B := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),show t k = e by simp [t]]
      exact congrArg _ (Finset.prod_congr rfl fun l hl => by rw [show t l = r/2 from
        ite_eq_right (Finset.ne_of_mem_erase hl)])
    have h7 := h5 L φ hφ
    rw [ht'] at h7
    refine h7.trans ((mul_le_mul_of_nonneg_right hw (mul_nonneg hC.le (mul_nonneg
      (rate_pos _ _ he).le (mul_nonneg (rate_pos _ _ he).le hB.le)))).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (price_small (b k) he he1)
      (show 0 ≤ A * C * B by positivity))
    ring
  · let A := 27 * (3 / 2) ^ 3 * K
    let B := ∏ k, rate (5/4) (b k) r
    have hA : 0 < A := by positivity
    have hB : 0 < B := Finset.prod_pos fun _ _ => rate_pos _ _ hr
    refine ⟨A * C * B,by positivity,fun M L hM hMr hMp hMu => ?_⟩
    have hm : 0 < M := by linarith
    let φ := far (r / 2) M u
    have hs (x) (hx : x ∈ tsupport φ) : M ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 * M := by
      have := far_region hδ (by linarith [norm_nonneg u]) hx
      simpa only [Set.mem_ofPred_eq,sub_zero] using this
    have hφ (k) (y) (hy : y ∈ tsupport φ) : 4 * r ≤ ‖y - p k‖ ∧ 4 * (M/8) ≤ ‖y - p k‖ := by
      constructor <;> linarith [(hs y hy).1,norm_le_pi_norm p k,norm_sub_norm_le y (p k)]
    filter_upwards [h1 (fun _ => r) (M/8) (fun _ => hr) (by positivity)
      (fun k l hkl => (hp k l hkl).le),(tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : 0 < 3 / 2 * M)).eventually_ge_atTop 1] with R h5 h6
    have hw : ((sample R L φ).sum fun _ r => |r|) ≤ A := by
      refine (weight_ball (L := L) (c := 0) (r := 3 / 2 * M) (K := K / M ^ 3)
        (f := φ) (fun y hy => mem_closedBall_zero_iff.mpr (hs y hy).2)
        (fun y => h3 _ _ _ y hδ (by linarith)) (by positivity) h6 true).trans_eq ?_
      unfold A
      field_simp
    refine (h5 L φ hφ).trans ((mul_le_mul_of_nonneg_right hw (mul_nonneg hC.le
      (mul_nonneg (rate_pos _ _ (by positivity)).le hB.le))).trans_eq ?_)
    simp only [rate,Bool.false_eq_true,ite_false,B]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
