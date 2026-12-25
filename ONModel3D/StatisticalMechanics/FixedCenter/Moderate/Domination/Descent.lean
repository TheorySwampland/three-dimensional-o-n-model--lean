module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Polarization

/-! The descent of section 2 of research/critical-state/work/moderate.md. Among the tables
of labels with the largest partition function, one with the fewest edges with distinct
labels has none. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory

variable {V E B X Ω : Type} [Fintype E] {site : E × Bool → V}

open Classical in
/-- The number of edges with distinct labels. -/
def skew (t : E × Bool → B) : ℕ := ∑ e, if t (e, false) = t (e, true) then 0 else 1

theorem Mirror.skew_lt (M : Mirror site) (t : E × Bool → B) {e : E}
    (he : ¬ (M.lower (site (e, false)) ↔ M.lower (site (e, true))))
    (ht : t (e, false) ≠ t (e, true)) :
    skew (M.low t) + skew (M.low (t ∘ M.dart)) < 2 * skew t := by
  classical
  let n (e : E) : ℕ := if M.lower (site (e, false)) ↔ M.lower (site (e, true)) then
    (if t (e, false) = t (e, true) then 0 else 1) else 0
  have hn (e : E) : n (M.edge e) =
      if M.lower (site (e, false)) ↔ M.lower (site (e, true)) then
        (if t (M.dart (e, false)) = t (M.dart (e, true)) then 0 else 1) else 0 := by
    have hl (b : Bool) : M.lower (site (M.dart (e, b))) ↔ ¬ M.lower (site (e, b)) := by
      rw [M.site_dart, M.lower_flip]
    have h0 := hl false
    have h1 := hl true
    unfold dart at h0 h1 ⊢
    cases hr : M.turn e
    · simp only [hr, Bool.xor_false] at h0 h1 ⊢
      simp only [n, h0, h1, not_iff_not]
    · simp only [hr, Bool.xor_true, Bool.not_false, Bool.not_true] at h0 h1 ⊢
      simp only [n, h0, h1, not_iff_not, eq_comm (a := t (M.edge e, false)),
        iff_comm (a := M.lower (site (e, true)))]
  have h1 : skew (M.low t) + skew (M.low (t ∘ M.dart)) = ∑ e, n e + ∑ e, n (M.edge e) := by
    rw [skew, skew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hn]
    by_cases h : M.lower (site (e, false)) ↔ M.lower (site (e, true))
    · by_cases h0 : M.lower (site (e, false))
      · simp [n, low, h0, h.mp h0]
      · have h1 : ¬ M.lower (site (e, true)) := fun h' => h0 (h.mpr h')
        simp [n, low, h0, h1, M.dart_dart, add_comm]
    · obtain ⟨h2, h3⟩ := M.cross e h
      have hd (b : Bool) : M.dart (e, b) = (e, !b) := by simp [dart, h2, h3]
      by_cases h0 : M.lower (site (e, false))
      · have h1 : ¬ M.lower (site (e, true)) := fun h' => h ⟨fun _ => h', fun _ => h0⟩
        simp [n, low, h0, h1, hd]
      · have h1 : M.lower (site (e, true)) := by
          by_contra h'
          exact h ⟨fun a => (h0 a).elim, fun a => (h' a).elim⟩
        simp [n, low, h0, h1, hd]
  rw [h1, Equiv.sum_comp M.edge n, ← two_mul]
  refine Nat.mul_lt_mul_of_pos_left ?_ two_pos
  refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e, Finset.mem_univ e, ?_⟩
  · dsimp only [n]
    split_ifs <;> simp
  · simp only [n, ite_eq_right he, ite_eq_right ht, zero_lt_one]

variable [Fintype V] [MeasurableSpace X] [MeasurableSpace Ω]
  {γ : Measure Ω} [IsProbabilityMeasure γ] {φ : B → X → Ω → ℝ} {D : Ω → ℝ}
  (hφ : Enveloped γ φ D) (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → ℝ} (hw : Measurable w) {W : ℝ} (hW : 1 ≤ W) (hwW : ∀ x, |w x| ≤ W)
include hφ hw hW hwW

theorem exists_even_table [Finite B]
    (hm : ∀ e, ∃ M : Mirror site, ¬ (M.lower (site (e, false)) ↔ M.lower (site (e, true))))
    (t : E × Bool → B) : ∃ s : E × Bool → B, (∀ e, s (e, false) = s (e, true)) ∧
      total γ φ w site μ t ≤ total γ φ w site μ s := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun s : E × Bool → B => total γ φ w site μ s) ⟨t, Finset.mem_univ t⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s : E × Bool → B => total γ φ w site μ s = total γ φ w site μ m)
    skew ⟨m, by simp⟩
  have hs : total γ φ w site μ s = total γ φ w site μ m := (Finset.mem_filter.mp hs).2
  refine ⟨s, fun e => ?_, (hmax t (Finset.mem_univ t)).trans_eq hs.symm⟩
  by_contra he
  obtain ⟨M, hM⟩ := hm e
  have h := M.two_total_le μ hφ hw hW hwW s
  have h1 := hmax (M.low s) (Finset.mem_univ _)
  have h2 := hmax (M.low (s ∘ M.dart)) (Finset.mem_univ _)
  have h3 := hmin (M.low s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have h4 := hmin (M.low (s ∘ M.dart)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have h5 := M.skew_lt s hM he
  omega

/-- Every table is dominated by a kernel above the pairings with equal labels. -/
theorem total_le [Finite B]
    (hm : ∀ e, ∃ M : Mirror site, ¬ (M.lower (site (e, false)) ↔ M.lower (site (e, true))))
    (hw0 : ∀ x, 0 ≤ w x) {K : X → X → ℝ} (h0 : ∀ p x y, 0 ≤ kernel γ φ p p x y)
    (hK : ∀ p x y, kernel γ φ p p x y ≤ K x y)
    (hi : Integrable (fun σ : V → X => (∏ e, K (σ (site (e, false))) (σ (site (e, true)))) *
      ∏ v, w (σ v)) (Measure.pi fun _ => μ)) (t : E × Bool → B) :
    total γ φ w site μ t ≤ ∫ σ : V → X, (∏ e, K (σ (site (e, false))) (σ (site (e, true)))) *
      ∏ v, w (σ v) ∂Measure.pi fun _ => μ := by
  obtain ⟨s, hs, hle⟩ := exists_even_table hφ μ hw hW hwW hm t
  have hb (σ : V → X) (e : E) : bond γ φ site s σ e =
      kernel γ φ (s (e, true)) (s (e, true)) (σ (site (e, false))) (σ (site (e, true))) := by
    rw [bond, hs]
  have hp (σ : V → X) : 0 ≤ ∏ v, w (σ v) := Finset.prod_nonneg fun v _ => hw0 _
  refine hle.trans (integral_mono_of_nonneg (.of_forall fun σ => ?_) hi (.of_forall fun σ => ?_))
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => by rw [hb]; exact h0 _ _ _) (hp σ)
  · exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
      (fun e _ => by rw [hb]; exact h0 _ _ _) fun e _ => by rw [hb]; exact hK _ _ _) (hp σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
