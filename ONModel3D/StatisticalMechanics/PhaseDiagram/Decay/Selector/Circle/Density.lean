module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.OddSite

/-! The density bound at points in general position, nullcone/diagram.md (1) with a constant
which depends on the number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum)

variable {N : ℕ+} {i j m : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The marks are the first of `n + 1` sites. -/
theorem word_first (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin (n + 1) → Fin N → ℝ) (x : Fin (n + 1) → Site) :
    word i j ν R (fun k => f k.castSucc) (fun k => x k.castSucc) Finset.univ Finset.univ =
      word i j ν R f x (others (Fin.last n)) (others (Fin.last n)) := by
  have h1 : others (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
    ext k
    induction k using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast k => simp [Fin.castSucc_ne_last]
  have h2 : read ν (fun k => null i (f (Fin.castSucc k))) (fun k => x k.castSucc) Finset.univ
      Finset.univ = read ν (fun k => null i (f k)) x (others (Fin.last n)) (others (Fin.last n)) := by
    simp only [read, h1, Finset.prod_map]
    rfl
  rw [word, word, h2, Finset.sdiff_self, Finset.sdiff_self, h1, Finset.card_map, Finset.card_empty,
    Finset.card_empty]

/-- A further point in general position at a distance between one and a constant. -/
theorem exists_point (p : Fin n → Space) {L : ℝ} (hL : 1 ≤ L) (hd : ∀ k l, ‖p k - p l‖ ≤ L)
    (hp : Apart p) : ∃ o : Space, Apart (Fin.snoc p o : Fin (n + 1) → Space) ∧
      ∀ k, 1 ≤ ‖o - p k‖ ∧ ‖o - p k‖ ≤ 6 * L + 6 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun k l h => absurd (Subsingleton.elim (α := Fin 1) k l) h, fun k => k.elim0⟩
  let q := p ⟨0, hn⟩
  -- one real number moves all coordinates of `q`
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc (L + 1) (L + 2), ∀ (k : Fin n) (a : Fin 3), q a + t ≠ p k a := by
    have h1 : (Icc (L + 1) (L + 2)).Infinite := Icc_infinite (by linarith)
    obtain ⟨t, ht, hs⟩ := h1.exists_notMem_finite
      (Set.finite_range fun z : Fin n × Fin 3 => p z.1 z.2 - q z.2)
    exact ⟨t, ht, fun k a h' => hs ⟨(k, a), by simp only [← h']; ring⟩⟩
  let o : Space := WithLp.toLp 2 fun a => q a + t
  have ho (a : Fin 3) : o a = q a + t := rfl
  have hsub : ‖o - q‖ ^ 2 = 3 * t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, ho, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h2 : t ≤ ‖o - q‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsub]
    nlinarith
  have h3 : ‖o - q‖ ≤ 2 * t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsub]
    nlinarith
  refine ⟨o, fun k l hkl a => ?_, fun k => ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hkl
      | cast l =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, ho]
        exact ht' l a
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, ho]
        exact (ht' k a).symm
      | cast l =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hp k l (fun h' => hkl (by rw [h'])) a
  · have h4 := hd ⟨0, hn⟩ k
    have h5 : ‖o - q‖ ≤ ‖o - p k‖ + ‖q - p k‖ := by
      rw [← norm_neg (q - p k), neg_sub]
      exact (by rw [sub_add_sub_cancel] : ‖o - q‖ = ‖(o - p k) + (p k - q)‖).trans_le (norm_add_le _ _)
    have h6 : ‖o - p k‖ ≤ ‖o - q‖ + ‖q - p k‖ :=
      (by rw [sub_add_sub_cancel] : ‖o - p k‖ = ‖(o - q) + (q - p k)‖).trans_le (norm_add_le _ _)
    constructor
    · linarith [ht.1]
    · linarith [ht.2]

/-- The double labels with compensating directions, for an even and for an odd number of marks. -/
theorem word_density (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hL : Low i j ν) (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν) (n : ℕ) (hn : 1 ≤ n)
    {L : ℝ} (hL1 : 1 ≤ L) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ p : Fin n → Space, Apart p →
      (∀ k l, ‖p k - p l‖ ≤ L) → ∃ f : Fin n → Fin N → ℝ,
        (∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 = 1) ∧
        (∀ k l, k ≠ l → c ≤ edge i f p k l) ∧
        ∀ᶠ R : ℕ in atTop,
          word i j ν R f (fun l => corner R (p l)) Finset.univ Finset.univ ≤ K := by
  obtain ⟨a₀, b, ha₀, hab⟩ := id hα
  have hb : 0 < b := by
    obtain ⟨R, hR⟩ := hab.exists
    linarith [hR.1, hR.2]
  have hb' : ∀ᶠ R in atTop, Chain.coefficient i j ν R ≤ b := hab.mono fun R h => h.2
  have hne {p : Fin n → Space} (hp : Apart p) (k l : Fin n) (hkl : k ≠ l) : p k ≠ p l :=
    fun h' => hp k l hkl 0 (by rw [h'])
  obtain ⟨c, C, hc, hc1, hC, hdir⟩ := exists_direction (i := i) hij.symm hm hjm n hL1
  rcases Nat.even_or_odd' n with ⟨a, ha | ha⟩
  · have ha1 : 1 ≤ a := by omega
    refine ⟨c, (C * ((n + n : ℕ) + 1)) ^ (n + n) * ((b ^ 2 / 2 + b / 2) * (2 ^ n + n) *
      (C * ((n + n : ℕ) + 1)) ^ (n + n) / (a * c ^ a)) ^ a + 1, hc, by positivity,
      fun p hp hd => ?_⟩
    obtain ⟨f, g, hf, -, -, he⟩ := hdir p (hne hp) hd
    have hf' : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1 := fun l => (hf l).le
    refine ⟨f, hf, fun k l hkl => (he k l hkl).1, ?_⟩
    have hW (k l : Fin n) : edge i f p k l ≤ C := by
      by_cases hkl : k = l
      · rw [hkl, edge, sub_self, norm_zero, inv_zero, mul_zero]
        linarith
      · exact (he k l hkl).2
    obtain ⟨h1, h2, -⟩ := psi_le (b := b) edge_comm (edge_nonneg hf') hc
      (fun k l hkl => (he k l hkl).1) hC hW hb.le ha1 ha ⟨0, by omega⟩
    filter_upwards [word_psi h hij hL hP hα hb' hf hp ha1 ha h1 one_pos] with R hR
    exact hR.trans (add_le_add_left h2 1)
  · -- the auxiliary point
    have ha1 : 1 ≤ a + 1 := by omega
    set c' := min c (6 * L + 6)⁻¹ with hc'
    have hc'0 : 0 < c' := lt_min hc (by positivity)
    set M := n + 1 with hM
    have hMa : M = 2 * (a + 1) := by omega
    have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
    refine ⟨c, N * ((C * ((M + M : ℕ) + 1)) ^ (M + M) * ((b ^ 2 / 2 + b / 2) * (2 ^ M + M) *
      (C * ((M + M : ℕ) + 1)) ^ (M + M) / ((a + 1 : ℕ) * c' ^ (a + 1))) ^ (a + 1) + 1), hc,
      by positivity, fun p hp hd => ?_⟩
    obtain ⟨f, g, hf, hg, hgf, he⟩ := hdir p (hne hp) hd
    refine ⟨f, hf, fun k l hkl => (he k l hkl).1, ?_⟩
    obtain ⟨o, ho, hod⟩ := exists_point p hL1 hd hp
    let F : Fin (n + 1) → Fin N → ℝ := Fin.snoc f 0
    let P : Fin (n + 1) → Space := Fin.snoc p o
    have hF (k : Fin n) : F k.castSucc = f k := by simp [F]
    have hFl : F (Fin.last n) = 0 := by simp [F]
    have hPk (k : Fin n) : P k.castSucc = p k := by simp [P]
    have hPl : P (Fin.last n) = o := by simp [P]
    have hs0 (e : Fin N → ℝ) : skew i 0 e = 1 ∧ skew i e 0 = 1 := by simp [skew]
    have hF1 (l : Fin (n + 1)) (hl : l ≠ Fin.last n) : ∑ a ∈ Finset.univ.erase i, F l a ^ 2 = 1 := by
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      rw [hF]
      exact hf k
    have hF2 : ∀ l, ∑ a ∈ Finset.univ.erase i, F l a ^ 2 ≤ 1 := fun l => by
      by_cases hl : l = Fin.last n
      · rw [hl, hFl]
        simp
      · exact (hF1 l hl).le
    have hG (l : Fin (n + 1)) : 1 ≤ skew i g (F l) := by
      induction l using Fin.lastCases with
      | last => rw [hFl, (hs0 g).2]
      | cast k => rw [hF]; exact hgf k
    have hoe (k : Fin n) : c' ≤ ‖o - p k‖⁻¹ ∧ ‖o - p k‖⁻¹ ≤ C := by
      obtain ⟨h1, h2⟩ := hod k
      constructor
      · exact (min_le_right _ _).trans (inv_anti₀ (by linarith) h2)
      · exact (inv_le_one_of_one_le₀ h1).trans hC
    have hE (k l : Fin (n + 1)) (hkl : k ≠ l) : c' ≤ edge i F P k l ∧ edge i F P k l ≤ C := by
      induction k using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => exact absurd rfl hkl
        | cast l =>
          rw [edge, hFl, (hs0 _).1, one_mul, hPl, hPk]
          exact hoe l
      | cast k =>
        induction l using Fin.lastCases with
        | last =>
          rw [edge, hFl, (hs0 _).2, one_mul, hPl, hPk, norm_sub_rev]
          exact hoe k
        | cast l =>
          have h1 := he k l fun h' => hkl (by rw [h'])
          rw [edge, hF, hF, hPk, hPk]
          exact ⟨(min_le_left _ _).trans h1.1, h1.2⟩
    have hW (k l : Fin (n + 1)) : edge i F P k l ≤ C := by
      by_cases hkl : k = l
      · rw [hkl, edge, sub_self, norm_zero, inv_zero, mul_zero]
        linarith
      · exact (hE k l hkl).2
    obtain ⟨h1, -, h2⟩ := psi_le (b := b) edge_comm (edge_nonneg hF2) hc'0
      (fun k l hkl => (hE k l hkl).1) hC hW hb.le ha1 hMa (Fin.last n)
    filter_upwards [word_psi_odd h hij hL hP hα hb' hF1 hFl hg one_pos hG ho ha1 hMa h1 one_pos]
      with R hR
    have h3 := word_first i j ν R F fun l => corner R (P l)
    simp only [hF, hPk] at h3
    rw [h3]
    exact hR.trans (mul_le_mul_of_nonneg_left (add_le_add_left h2 1) hN.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
