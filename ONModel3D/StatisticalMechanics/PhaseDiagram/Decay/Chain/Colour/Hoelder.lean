module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Moment

/-! The input `Moment` of the coloured words, and the bound of all words of windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_paint (L R : ℕ) (d : Paint N) : Continuous (d.value i j ν L R) := by
  have hc (x : Site) (a : Fin N) : Continuous fun σ : SpinConfiguration N => (((σ x).val a : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp (continuous_spin N x))
  refine (continuous_finsetSum _ fun x _ => continuous_const.mul ?_).div_const _
  cases d with
  | leg v f => exact continuous_finsetSum _ fun a _ => continuous_const.mul (hc x a)
  | tensor T f =>
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((hc x a).mul (hc x b))

theorem continuous_planeSize (R : ℕ) (d : Bool) (w : Site →₀ ℝ) (a b : Fin N) :
    Continuous fun σ : SpinConfiguration N => planeSize i j ν R d w σ a b := by
  unfold planeSize
  split_ifs
  · exact ((continuous_planar a b d w).div_const _).norm
  · exact continuous_const

/-- All moments of a window of any colours. -/
theorem moment (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) : Moment i j ν := by
  intro L n H
  obtain ⟨C₁,R₁,hC₁,h1⟩ := plane_moment h hij hf true (L + 1) n (Nat.le_add_left 1 L)
  obtain ⟨C₂,R₂,hC₂,h2⟩ := plane_moment h hij hf false (L + 1) n (Nat.le_add_left 1 L)
  let C := C₁ + C₂ + 1
  let k := Finset.univ (α := Fin N × Fin N)
  refine ⟨1 + (2 * |H|) ^ (2 * n) * ((k.card : ℝ) ^ (2 * n) * (k.card * (C * |H| ^ (2 * n)))),
    max (max R₁ R₂) 1,fun R hR d hd hH => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hH0 : 0 ≤ H := by
    cases d with
    | leg v f => exact (abs_nonneg _).trans (hH.2 0)
    | tensor T f => exact (abs_nonneg _).trans (hH.2 0)
  have hf1 (x : Space) : |d.window x| ≤ H := by
    cases d with
    | leg v f => exact hH.2 x
    | tensor T f => exact hH.2 x
  rw [abs_of_nonneg hH0]
  set w := sample R L d.window
  have hw : w.support ⊆ box ((L + 1) * R) := fun x hx =>
    Ratio.box_mono (Nat.mul_le_mul_right R (Nat.le_succ L)) (sample_support hx).1
  have hw1 (x : Site) : |w x| ≤ H / (R:ℝ) ^ 3 := by
    rw [sample_apply]
    split_ifs
    · rw [abs_div,abs_of_pos (pow_pos hR' 3)]
      gcongr
      exact hf1 _
    · rw [abs_zero]
      positivity
  let q (σ : SpinConfiguration N) (p : Fin N × Fin N) : ℝ := planeSize i j ν R d.isDouble w σ p.1 p.2
  have hq (σ : SpinConfiguration N) (p : Fin N × Fin N) : 0 ≤ q σ p := planeSize_nonneg _ _ _ _ _ _
  have cq (p : Fin N × Fin N) : Continuous fun σ => q σ p ^ (2 * n) :=
    (continuous_planeSize R d.isDouble w p.1 p.2).pow _
  have ic {g : SpinConfiguration N → ℝ} (hg : Continuous g) : Integrable g ν.toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm (p : Fin N × Fin N) : ∫ σ, q σ p ^ (2 * n) ∂ν.toMeasure ≤ C * H ^ (2 * n) := by
    have hC : 0 ≤ C * H ^ (2 * n) := by positivity
    by_cases hp : p.1 = p.2
    · have e1 (σ : SpinConfiguration N) : q σ p = 0 := by simp [q,planeSize,hp]
      simp only [e1]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [mul_zero,pow_zero,integral_const,probReal_univ,one_smul,mul_one,C]
        linarith
      · rw [zero_pow (by omega),integral_zero]
        exact hC
    · have e1 (σ : SpinConfiguration N) : q σ p =
          ‖planar p.1 p.2 d.isDouble w σ / (unit i j ν R d.isDouble : ℂ)‖ := by simp [q,planeSize,hp]
      simp only [e1]
      rw [plane_change h hp hij]
      have h3 : (0:ℝ) ≤ H ^ (2 * n) := by positivity
      cases d.isDouble with
      | true =>
        refine (h1 R (((le_max_left _ _).trans (le_max_left _ _)).trans hR) w H hH0 hw hw1).trans ?_
        exact mul_le_mul_of_nonneg_right (by simp only [C]; linarith) h3
      | false =>
        refine (h2 R (((le_max_right _ _).trans (le_max_left _ _)).trans hR) w H hH0 hw hw1).trans ?_
        exact mul_le_mul_of_nonneg_right (by simp only [C]; linarith) h3
  have key (σ : SpinConfiguration N) : ‖d.value i j ν L R σ‖ ^ n ≤
      1 + (2 * H) ^ (2 * n) * ((k.card : ℝ) ^ (2 * n) * ∑ p ∈ k, q σ p ^ (2 * n)) := by
    have k1 := paint_size hij (Growth.double_pos h hij R) (Growth.axial_pos h hij R) L d hd hH σ
    have k2 : ∑ a, ∑ b, planeSize i j ν R d.isDouble w σ a b = ∑ p ∈ k, q σ p :=
      (Finset.sum_product Finset.univ Finset.univ fun p : Fin N × Fin N =>
        planeSize i j ν R d.isDouble w σ p.1 p.2).symm
    rw [k2] at k1
    have k3 : ‖d.value i j ν L R σ‖ ^ n ≤ 1 + ‖d.value i j ν L R σ‖ ^ (2 * n) := by
      rw [mul_comm 2 n,pow_mul]
      nlinarith [sq_nonneg (‖d.value i j ν L R σ‖ ^ n - 1)]
    have k4 := pow_le_pow_left₀ (norm_nonneg _) k1 (2 * n)
    rw [mul_pow] at k4
    have k5 := pow_sum_le k ⟨(i,i),Finset.mem_univ _⟩ (fun p _ => hq σ p) (2 * n)
    have k6 : (2 * H) ^ (2 * n) * (∑ p ∈ k, q σ p) ^ (2 * n) ≤
        (2 * H) ^ (2 * n) * ((k.card : ℝ) ^ (2 * n) * ∑ p ∈ k, q σ p ^ (2 * n)) := by gcongr
    linarith
  have i1 : Integrable (fun σ => ∑ p ∈ k, q σ p ^ (2 * n)) ν.toMeasure :=
    integrable_finsetSum _ fun p _ => ic (cq p)
  calc ∫ σ, ‖d.value i j ν L R σ‖ ^ n ∂ν.toMeasure ≤ ∫ σ, (1 + (2 * H) ^ (2 * n) *
        ((k.card : ℝ) ^ (2 * n) * ∑ p ∈ k, q σ p ^ (2 * n))) ∂ν.toMeasure :=
        integral_mono (ic ((continuous_paint L R d).norm.pow n))
          ((integrable_const 1).add ((i1.const_mul _).const_mul _)) key
    _ = 1 + (2 * H) ^ (2 * n) * ((k.card : ℝ) ^ (2 * n) * ∑ p ∈ k, ∫ σ, q σ p ^ (2 * n) ∂ν.toMeasure) := by
        rw [integral_add (integrable_const 1) ((i1.const_mul _).const_mul _),integral_const_mul,
          integral_const_mul,integral_finsetSum _ fun p _ => ic (cq p)]
        simp
    _ ≤ _ := by
        have k7 : ∑ p ∈ k, ∫ σ, q σ p ^ (2 * n) ∂ν.toMeasure ≤ k.card * (C * H ^ (2 * n)) :=
          (Finset.sum_le_card_nsmul _ _ _ fun p _ => hm p).trans_eq (nsmul_eq_mul _ _)
        gcongr

theorem prod_le_sum {m n : ℕ} (hm : m ≤ n) {t : Fin m → ℝ} (ht : ∀ k, 0 ≤ t k) :
    ∏ k, t k ≤ 1 + ∑ k, t k ^ n := by
  have h0 : 0 ≤ ∑ k, t k ^ n := Finset.sum_nonneg fun k _ => pow_nonneg (ht k) n
  by_cases h : ∀ k, t k ≤ 1
  · exact (Finset.prod_le_one₀ (fun k _ => ht k) fun k _ => h k).trans (by linarith)
  · push Not at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨l,-,hl⟩ := Finset.exists_max_image Finset.univ t ⟨k,Finset.mem_univ k⟩
    have h1 : 1 ≤ t l := hk.le.trans (hl k (Finset.mem_univ k))
    have h2 : ∏ k, t k ≤ t l ^ m := by
      refine (Finset.prod_le_prod₀ (fun k _ => ht k) fun k _ => hl k (Finset.mem_univ k)).trans_eq ?_
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have h3 : t l ^ n ≤ ∑ k, t k ^ n :=
      Finset.single_le_sum (f := fun k => t k ^ n) (fun k _ => pow_nonneg (ht k) n) (Finset.mem_univ l)
    have h4 : t l ^ m ≤ t l ^ n := pow_le_pow_right₀ h1 hm
    linarith

/-- All words of windows of a bounded height are bounded. -/
theorem paint_bound (hm : Moment i j ν) (L n : ℕ) (H : ℝ) : ∃ (C : ℝ) (R₀ : ℕ), ∀ R ≥ R₀,
    ∀ W : List (Paint N), W.length ≤ n → (∀ d ∈ W, d.Pure ∧ d.Small H) → ‖paint i j ν L R W‖ ≤ C := by
  obtain ⟨C,R₀,h1⟩ := hm L n H
  refine ⟨1 + n * |C|,R₀,fun R hR W hn hW => ?_⟩
  have ic {g : SpinConfiguration N → ℝ} (hg : Continuous g) : Integrable g ν.toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have cv (k : Fin W.length) := continuous_paint (i := i) (j := j) (ν := ν) L R (W.get k)
  have e1 (σ : SpinConfiguration N) : ‖(W.map fun d => d.value i j ν L R σ).prod‖ =
      ∏ k : Fin W.length, ‖(W.get k).value i j ν L R σ‖ := by
    rw [← norm_prod]
    congr 1
    rw [← List.prod_ofFn]
    congr 1
    conv_lhs => rw [← List.ofFn_get W,List.map_ofFn]
    rfl
  calc ‖paint i j ν L R W‖ ≤ ∫ σ, ‖(W.map fun d => d.value i j ν L R σ).prod‖ ∂ν.toMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ σ, (1 + ∑ k : Fin W.length, ‖(W.get k).value i j ν L R σ‖ ^ n) ∂ν.toMeasure := by
        simp only [e1]
        refine integral_mono (ic (continuous_finsetProd _ fun k _ => (cv k).norm))
          ((integrable_const 1).add (integrable_finsetSum _ fun k _ => ic ((cv k).norm.pow n)))
            fun σ => prod_le_sum hn fun k => norm_nonneg _
    _ = 1 + ∑ k : Fin W.length, ∫ σ, ‖(W.get k).value i j ν L R σ‖ ^ n ∂ν.toMeasure := by
        have i2 : Integrable (fun σ => ∑ k : Fin W.length, ‖(W.get k).value i j ν L R σ‖ ^ n) ν.toMeasure :=
          integrable_finsetSum _ fun k _ => ic ((cv k).norm.pow n)
        have e2 : ∫ σ, ∑ k : Fin W.length, ‖(W.get k).value i j ν L R σ‖ ^ n ∂ν.toMeasure =
            ∑ k : Fin W.length, ∫ σ, ‖(W.get k).value i j ν L R σ‖ ^ n ∂ν.toMeasure :=
          integral_finsetSum _ fun k _ => ic ((cv k).norm.pow n)
        rw [integral_add (integrable_const 1) i2,e2]
        simp
    _ ≤ 1 + W.length * |C| := by
        have h2 : ∑ k : Fin W.length, ∫ σ, ‖(W.get k).value i j ν L R σ‖ ^ n ∂ν.toMeasure ≤
            (Finset.univ (α := Fin W.length)).card * |C| :=
          (Finset.sum_le_card_nsmul _ _ _ fun k _ => (h1 R hR _ (hW _ (List.get_mem W k)).1
            (hW _ (List.get_mem W k)).2).trans (le_abs_self C)).trans_eq (nsmul_eq_mul _ _)
        rw [Finset.card_univ,Fintype.card_fin] at h2
        linarith
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
