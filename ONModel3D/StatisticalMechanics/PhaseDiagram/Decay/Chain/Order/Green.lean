module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Window

/-! Control both Green remainders for a mixed word of arbitrary tensor order
and collect all contractions. The marked points need a common separating axis. -/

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
  {u : Space} {p : Fin n → Space} {r : ℝ} {a : Fin 3}

open Metric

theorem Context.errors_all (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (ha : ∀ k l, k ≠ l → p k a ≠ p l a)
    (hs : ∀ k, u a ≠ p k a) (hr : 0 < r)
    (hp : ∀ k l, k ≠ l → 4 * r < ‖p k - p l‖) (hu : ∀ k, 4 * r < ‖u - p k‖) :
    Errors i j ν f (position b g p) p u r := by
  obtain ⟨C,hC,h1⟩ := H.window_scale hf hg hr ha hs hu
  obtain ⟨K,hK,h2,h3⟩ := exists_window_bound
  have hδ := half_pos hr
  constructor
  · intro k
    let A : ℝ := 27 * 6 ^ 3 * (K / (r ^ 2 * 4))
    have hA : 0 < A := by positivity
    refine ⟨C * A,by positivity,fun e L he he1 he' => ?_⟩
    have h4 : ∀ x, ‖x - p k‖ ≤ 3 / 2 * (4 * e) → r ≤ ‖x - u‖ := fun x hx => by
      have h5 := norm_sub_le_norm_sub_add_norm_sub u x (p k)
      rw [norm_sub_rev u x] at h5
      linarith [hu k]
    let φ := remnant (r / 2) (4 * e) u (p k)
    have hh (y) (hy : y ∈ tsupport φ) : 4 * e ≤ ‖y - p k‖ ∧ ‖y - p k‖ ≤ 6 * e := by
      have h5 := near_region hδ (by positivity) (by linarith) h4 hy
      exact ⟨h5.1,by linarith [h5.2]⟩
    have hb (y) : |φ y| ≤ K / (r ^ 2 * (4 * e)) :=
      h2 _ _ _ _ _ y hδ (by positivity) (by linarith) h4
    have hw : ∀ᶠ R : ℕ in atTop, ((sample R L φ).sum fun _ r => |r|) ≤ A * e ^ 2 := by
      filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : 0 < 6 * e)).eventually_ge_atTop 1] with R hR
      refine (weight_ball (L := L) (c := p k) (r := 6 * e) (K := K / (r ^ 2 * (4 * e)))
        (f := φ) (fun y hy => mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hh y hy).2))
        hb (by positivity) hR true).trans_eq ?_
      unfold A
      field_simp
    have hφ (y) (hy : y ∈ tsupport φ) : e ≤ ‖y - u‖ ∧ ∀ l, e ≤ ‖y - p l‖ := by
      obtain ⟨h5,h6⟩ := hh y hy
      refine ⟨by linarith [h4 y (by linarith)],fun l => ?_⟩
      by_cases hl : l = k
      · rw [hl]
        linarith
      · have h7 := norm_sub_le_norm_sub_add_norm_sub (p k) y (p l)
        rw [norm_sub_rev (p k) y] at h7
        linarith [hp k l (Ne.symm hl)]
    filter_upwards [h1 L φ _ _ _ he (by positivity) (by positivity) hb hw hφ] with R hR
    have he2 : e ≤ e ^ (1/4:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge he he1 (by norm_num : (1/4:ℝ) ≤ 1)
    exact hR.trans ((le_of_eq (show C * (A * e ^ 2) / e = C * A * e by field_simp)).trans
      (mul_le_mul_of_nonneg_left he2 (by positivity)))
  · let A := 27 * (3 / 2) ^ 3 * K
    have hA : 0 < A := by positivity
    refine ⟨2 * C * A,by positivity,fun M L hM _ hMp hMu => ?_⟩
    have hm : 0 < M := by linarith
    let φ := far (r / 2) M u
    have hfar (x) (hx : x ∈ tsupport φ) : M ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 * M := by
      have := far_region hδ (by linarith [norm_nonneg u]) hx
      simpa only [Set.mem_ofPred_eq,sub_zero] using this
    have hb (y) : |φ y| ≤ K / M ^ 3 := h3 _ _ _ y hδ (by linarith)
    have hw : ∀ᶠ R : ℕ in atTop, ((sample R L φ).sum fun _ r => |r|) ≤ A := by
      filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : 0 < 3 / 2 * M)).eventually_ge_atTop 1] with R hR
      refine (weight_ball (L := L) (c := 0) (r := 3 / 2 * M) (K := K / M ^ 3)
        (f := φ) (fun y hy => mem_closedBall_zero_iff.mpr (hfar y hy).2)
        hb (by positivity) hR true).trans_eq ?_
      unfold A
      field_simp
    have hφ (y) (hy : y ∈ tsupport φ) : M/2 ≤ ‖y - u‖ ∧ ∀ k, M/2 ≤ ‖y - p k‖ := by
      refine ⟨by linarith [(hfar y hy).1,norm_sub_norm_le y u],fun k => ?_⟩
      linarith [(hfar y hy).1,norm_le_pi_norm p k,norm_sub_norm_le y (p k)]
    filter_upwards [h1 L φ _ _ _ (half_pos hm) hA (by positivity) hb hw hφ] with R hR
    have hm' : M⁻¹ ≤ (M/8) ^ (-(1/2):ℝ) := by
      rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
      have hs : √(M/8) ≤ M := (Real.sqrt_le_iff).mpr ⟨hm.le,by nlinarith⟩
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hs
    exact hR.trans ((le_of_eq (show C * A / (M / 2) = 2 * C * A * M⁻¹ by ring)).trans
      (mul_le_mul_of_nonneg_left hm' (by positivity)))

theorem Context.rule (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (ha : ∀ k l, k ≠ l → p k a ≠ p l a)
    (hu : ∀ k, u a ≠ p k a) : Rule i j ν f u b g p :=
  H.row_rule hf hg ha hu fun _ hr hp hs => H.errors_all hf hg ha hu hr hp hs


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
