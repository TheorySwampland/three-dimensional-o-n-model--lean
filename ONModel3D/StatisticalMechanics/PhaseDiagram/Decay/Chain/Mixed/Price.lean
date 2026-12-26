module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Project

/-! The per-label size estimate for the rows needed by the first two coefficients.
We apply the planar size estimate at the actual sites before testing with the window. -/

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
  {n : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ} {p : Fin n → Space}

theorem Context.price (H : Context i j β ν) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Fin n → ℝ, (∀ k, 0 < t k) → ∀ᶠ R : ℕ in atTop,
      ∀ (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site),
        (doubles b).card ≤ 2 → Admissible i g (doubles b) →
        (∀ k l, k ≠ l → t k * R ≤ dist (x k) (x l)) →
        |mean i j ν R (row b g x)| ≤ C * ∏ k, rate (5/4) (b k) (t k) := by
  obtain ⟨C,hC,h1⟩ := size H.state H.ne H.free (H.free.regular H.state H.ne)
    (by norm_num : (1:ℝ) < 5/4) n
  have hn : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
  refine ⟨Fintype.card (Fin n → Bool) * ((√2) ^ n * C),by positivity,fun t ht => ?_⟩
  filter_upwards [h1 t ht] with R hR b g x hb hg hx
  refine (row_projection H.state H.ne hb hg x).trans ?_
  rw [mul_assoc,← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  have h2 := hR (fun k => mark (b k,c k,x k)) fun k l hkl u hu v hv => by
    rw [mark_region hu,mark_region hv]
    exact hx k l hkl
  have he (k) : (mark (b k,c k,x k)).isDouble = b k := by
    cases h : b k <;> rfl
  have hw (k) : (mark (b k,c k,x k)).weight = 1 := by
    cases h : b k <;> simp [mark,Atom.weight,Atom.site]
  simp only [he,hw,one_mul] at h2
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two)
    ((Finset.univ \ doubles b).card_le_univ.trans_eq (Fintype.card_fin n)))
      (mul_nonneg hC.le (Finset.prod_nonneg fun k _ => (rate_pos _ _ (ht k)).le))

/-- The bound after inserting a test function. The distance allowances are in continuum
units and can be chosen separately for each label. -/
theorem Context.test_price (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hb : (doubles b).card ≤ 2) (p : Fin n → Space) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Fin n → ℝ) (d : ℝ), (∀ k, 0 < t k) → 0 < d →
      (∀ k l, k ≠ l → 4 * t k ≤ ‖p k - p l‖) → ∀ᶠ R : ℕ in atTop,
      ∀ (L : ℕ) (φ : Space → ℝ),
      (∀ k, ∀ y ∈ tsupport φ, 4 * t k ≤ ‖y - p k‖ ∧ 4 * d ≤ ‖y - p k‖) →
        |test i j ν f (position b g p) L R φ| ≤ ((sample R L φ).sum fun _ r => |r|) *
          (C * (rate (5/4) false d * ∏ k, rate (5/4) (b k) (t k))) := by
  obtain ⟨C,hC,h1⟩ := H.price (n+1)
  refine ⟨C,hC,fun t d ht hd hs => ?_⟩
  let τ : Fin (n+1) → ℝ := Fin.cons d t
  have ht' : ∀ k, 0 < τ k := fun k => Fin.cases hd (fun k => ht k) k
  have h2 : ∀ᶠ R : ℕ in atTop, ∀ k, 2 / (R:ℝ) ≤ τ k := eventually_all.mpr fun k =>
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_le_const (ht' k)
  filter_upwards [eventually_ge_atTop 1,h1 _ ht',h2] with R hR h3 h4 L φ hφ
  rw [test_eq]
  refine probe_bound fun y hy => ?_
  have h5 (k) : ‖point R (corner R (p k)) - p k‖ ≤ 2 / R := Tensor.norm_corner_le hR _
  have h6 (k) := hφ k _ (sample_support hy).2
  have hu (k) : 2 / (R:ℝ) ≤ t k := h4 k.succ
  have hv : 2 / (R:ℝ) ≤ d := h4 0
  have h7 := h3 (Fin.cons false b) (Fin.cons f g) (Fin.cons y fun k => corner R (p k))
    (by rwa [doubles_cons]) (admissible_cons hg hf) (fun k l hkl => ?_)
  · simpa only [row,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_succ,τ,leg,position] using h7
  · refine dist_lower hR ?_
    induction k using Fin.cases <;> induction l using Fin.cases
    · exact absurd rfl hkl
    · rename_i l
      simp only [τ,Fin.cons_zero,Fin.cons_succ]
      linarith [(h6 l).2,h5 l,norm_sub_le_norm_sub_add_norm_sub (point R y)
        (point R (corner R (p l))) (p l)]
    · rename_i k
      simp only [τ,Fin.cons_zero,Fin.cons_succ]
      rw [norm_sub_rev]
      linarith [(h6 k).1,ht k,hu k,h5 k,norm_sub_le_norm_sub_add_norm_sub (point R y)
        (point R (corner R (p k))) (p k)]
    · rename_i k l
      simp only [τ,Fin.cons_succ]
      have h8 := norm_sub_le_norm_sub_add_norm_sub (p k) (point R (corner R (p k))) (p l)
      rw [norm_sub_rev (p k) (point R (corner R (p k)))] at h8
      linarith [hs k l (fun h => hkl (by rw [h])),hu k,h5 k,h5 l,
        norm_sub_le_norm_sub_add_norm_sub (point R (corner R (p k))) (point R (corner R (p l))) (p l)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
