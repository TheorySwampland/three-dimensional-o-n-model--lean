module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Coefficient

/-! Doubling arbitrary signed labels with nonnegative spatial weights on a
zero-field graph, centerstep/repeat.md (1) with q = 2 and d = 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open LayerBridge.Capacity (exchange continuous_exchange mean_const)
open LeeYang (mean)
open PhaseDiagram.Decay.Product (value ray rays labels table table_nonneg mean_tags
  sheared slopes ray_causal)
open PhaseDiagram.Decay.Duration.Stable (sheared_perm)
open scoped ComplexConjugate

variable {I E L : Type*} [Fintype I] [Fintype E] {N : ℕ+}
  {u v : E → I} {J : E → ℝ} {i j : Fin N} {w : L → I → ℝ}

def sign (s : L → Bool) (a : L) : ℝ := if s a then 1 else -1

/-- Positive labels read z and negative labels read its conjugate. -/
def label (i j : Fin N) (w : L → I → ℝ) (s : L → Bool) (σ : I → Spin N) (a : L) : ℂ :=
  if s a then value i j (w a) σ else conj (value i j (w a) σ)

private theorem split_label (i j : Fin N) (hw : ∀ a, 0 ≤ w a) (s : L → Bool) (K : List L) :
    ∃ P M : List (I → ℝ), (∀ f ∈ P, 0 ≤ f) ∧ (∀ f ∈ M, 0 ≤ f) ∧
      (K.map (sign s)).prod = (-1) ^ M.length ∧
      (K.map fun a => ray i j (sign s a) (w a)).Perm (rays i j P M) ∧
      ∀ σ, (K.map (label i j w s σ)).prod = labels i j P M σ := by
  induction K with
  | nil => exact ⟨[], [], by simp [rays, labels]⟩
  | cons a K ih =>
    obtain ⟨P, M, hP, hM, he, hp, hg⟩ := ih
    cases h : s a
    · refine ⟨P, w a :: M, hP, List.forall_mem_cons.mpr ⟨hw a, hM⟩, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, he, List.length_cons, pow_succ']
        simp [sign, h]
      · rw [List.map_cons, show sign s a = -1 by simp [sign, h]]
        exact (hp.cons _).trans List.perm_middle.symm
      · intro σ
        rw [List.map_cons, List.prod_cons, hg]
        simp only [label, h, Bool.false_eq_true, ↓reduceIte, labels, Multiset.map_coe,
          Multiset.prod_coe, List.map_cons, List.prod_cons]
        ring
    · refine ⟨w a :: P, M, List.forall_mem_cons.mpr ⟨hw a, hP⟩, hM, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, he]
        simp [sign, h]
      · rw [List.map_cons, show sign s a = 1 by simp [sign, h]]
        exact hp.cons _
      · intro σ
        rw [List.map_cons, List.prod_cons, hg]
        simp only [label, h, ↓reduceIte, labels, Multiset.map_coe, Multiset.prod_coe,
          List.map_cons, List.prod_cons]
        ring

theorem label_reading (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ a, 0 ≤ w a)
    (s : L → Bool) (K : List L) :
    let R := reading u v J i (fun a => ray i j (sign s a) (w a)) (sign s) [] K
    0 ≤ R ∧ R = mean (exchange u v J) (fun σ => (K.map (label i j w s σ)).prod.re) := by
  obtain ⟨P, M, hP, hM, he, hp, hg⟩ := split_label i j hw s K
  dsimp only [reading]
  rw [he, sheared_perm i _ hp]
  have hn : 0 ≤ table u v J i j P M := table_nonneg hij hJ hP hM
  simp only [sheared, slopes, List.map_nil, List.prod_nil, one_mul, mean_tags hij,
    ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, hg]
  exact ⟨hn, rfl⟩

/-- Each doubled label costs at most a factor of sixteen. Both signs may be
used at the same site, without cancellation of the two radii. -/
theorem label_double [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hw : ∀ a, 0 ≤ w a)
    (s : L → Bool) (K : List L) :
    let H := exchange (N := N) u v J
    let F σ := (K.map (label i j w s σ)).prod
    0 ≤ mean H (fun σ => ((F σ) ^ 2).re) ∧
      mean H (fun σ => ((F σ) ^ 2).re) ≤
        16 ^ K.length * mean H (fun σ => (F σ).re) ^ 2 := by
  let d := fun a => ray i j (sign s a) (w a)
  have hd (a) : d a ∈ LeeYang.causal I i := ray_causal hij (hw a) (by
    unfold sign
    split <;> simp)
  have h (K) := label_reading (u := u) (v := v) hij hJ hw s K
  have ht := reading_double hJ hd (by simp) (fun A => (h A).1) K
  have he := (h (K ++ K)).2
  simp only [List.map_append, List.prod_append, ← sq] at he
  rw [(h []).2, (h K).2, he] at ht
  have h1 := mean_const (continuous_exchange (u := u) (v := v) (J := J) N) 1
  simp only [List.map_nil, List.prod_nil, Complex.one_re, h1, mul_one] at ht
  refine ⟨(h (K ++ K)).1.trans_eq he, ?_⟩
  have hs := (Real.sqrt_le_iff.mp ht).2
  rwa [mul_pow, ← pow_mul, mul_comm K.length, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num] at hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
