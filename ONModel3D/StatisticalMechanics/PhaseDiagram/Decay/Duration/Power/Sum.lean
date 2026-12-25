module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The sum over all positions of a product of nearest neighbour weights, the graph
sum of large-charge/tensorhardy.md, 求和与预测. The closest pair is removed first and its
positions are kept as fixed marks, so no graph has to be enumerated. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

variable {A X : Type} [Fintype A] [DecidableEq A] [DecidableEq X]
  {box : Finset X} {f : A → X → ℝ} {k : X → X → ℝ} {w : (A → X) → A → ℝ} {Φ : ℝ}

/-- The configurations which are free on `S` and equal to `y` elsewhere. -/
def free (box : Finset X) (S : Finset A) (y : A → X) : Finset (A → X) :=
  Fintype.piFinset fun a => if a ∈ S then box else {y a}

omit [DecidableEq X] in
theorem mem_free {S : Finset A} {x y : A → X} :
    x ∈ free box S y ↔ (∀ a ∈ S, x a ∈ box) ∧ ∀ a ∉ S, x a = y a := by
  simp only [free, Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun a ha => by simpa [ha] using h a, fun a ha => by simpa [ha] using h a⟩,
    fun h a => ?_⟩
  by_cases ha : a ∈ S
  · simpa [ha] using h.1 a ha
  · simpa [ha] using h.2 a ha

theorem sum_free {S : Finset A} {a : A} (ha : a ∈ S) (y : A → X) (H : (A → X) → ℝ) :
    ∑ x ∈ free box S y, H x =
      ∑ t ∈ box, ∑ x ∈ free box (S.erase a) (Function.update y a t), H x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x a) (t := box)
    fun x hx => (mem_free.mp hx).1 a ha]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  rw [Finset.mem_filter, mem_free, mem_free]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨fun b hb => h1 b (Finset.mem_of_mem_erase hb), fun b hb => ?_⟩
    by_cases hba : b = a
    · subst hba; simp
    · rw [Function.update_of_ne hba]
      exact h2 b fun h => hb (Finset.mem_erase.mpr ⟨hba, h⟩)
  · rintro ⟨h1, h2⟩
    have hxa : x a = t := by simpa using h2 a (Finset.notMem_erase a S)
    refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, hxa⟩
    · by_cases hba : b = a
      · subst hba; rwa [hxa]
      · exact h1 b (Finset.mem_erase.mpr ⟨hba, hb⟩)
    · have hba : b ≠ a := fun h => hb (h ▸ ha)
      have := h2 b fun h => hb (Finset.mem_of_mem_erase h)
      rwa [Function.update_of_ne hba] at this

/-- The weight `w x a` is the largest link from `a` to another label. -/
def Nearest (k : X → X → ℝ) (w : (A → X) → A → ℝ) : Prop :=
  ∀ x a, (∃ b, b ≠ a ∧ w x a = k (x a) (x b)) ∧ ∀ b, b ≠ a → k (x a) (x b) ≤ w x a

omit [DecidableEq X] in
/-- Removal of the closest label, or of the closest pair. -/
theorem Nearest.split (hw : Nearest k w) (hf : ∀ a t, 0 ≤ f a t) (hk : ∀ t u, 0 ≤ k t u)
    (hs : ∀ t u, k t u = k u t) {S : Finset A} (hS : S.Nonempty) (x : A → X) :
    ∏ a ∈ S, f a (x a) * w x a ≤
      ∑ a ∈ S, ∑ b ∈ Sᶜ, f a (x a) * k (x a) (x b) * ∏ c ∈ S.erase a, f c (x c) * w x c +
      ∑ a ∈ S, ∑ b ∈ S.erase a, f a (x a) * f b (x b) * k (x a) (x b) ^ 2 *
        ∏ c ∈ (S.erase a).erase b, f c (x c) * w x c := by
  have hwn (c : A) : 0 ≤ w x c := by
    obtain ⟨b, _, hb⟩ := (hw x c).1
    exact hb ▸ hk _ _
  have hp (T : Finset A) : 0 ≤ ∏ c ∈ T, f c (x c) * w x c :=
    Finset.prod_nonneg fun c _ => mul_nonneg (hf _ _) (hwn c)
  have h1 : 0 ≤ ∑ a ∈ S, ∑ b ∈ Sᶜ, f a (x a) * k (x a) (x b) *
      ∏ c ∈ S.erase a, f c (x c) * w x c := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hf _ _) (hk _ _)) (hp _)
  have h2 : 0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, f a (x a) * f b (x b) * k (x a) (x b) ^ 2 *
      ∏ c ∈ (S.erase a).erase b, f c (x c) * w x c := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (mul_nonneg (hf _ _) (hf _ _))
      (sq_nonneg _)) (hp _)
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (w x) hS
  obtain ⟨b, hba, hb⟩ := (hw x a).1
  by_cases hbS : b ∈ S
  · have hbe : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hbS⟩
    have hwb : w x b = w x a := le_antisymm (hmax b hbS)
      (by rw [hb, hs]; exact (hw x b).2 a hba.symm)
    refine le_add_of_nonneg_of_le h1 ?_
    refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun b => f a (x a) * f b (x b) *
      k (x a) (x b) ^ 2 * ∏ c ∈ (S.erase a).erase b, f c (x c) * w x c) (fun b _ => mul_nonneg
      (mul_nonneg (mul_nonneg (hf _ _) (hf _ _)) (sq_nonneg _)) (hp _)) hbe).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ S.erase a, f a (x a) * f b (x b) *
      k (x a) (x b) ^ 2 * ∏ c ∈ (S.erase a).erase b, f c (x c) * w x c) (fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (mul_nonneg (hf _ _) (hf _ _))
      (sq_nonneg _)) (hp _)) ha))
    rw [← Finset.mul_prod_erase S _ ha, ← Finset.mul_prod_erase (S.erase a) _ hbe, hwb, hb]
    ring
  · refine le_add_of_le_of_nonneg ?_ h2
    refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun b => f a (x a) *
      k (x a) (x b) * ∏ c ∈ S.erase a, f c (x c) * w x c) (fun b _ => mul_nonneg
      (mul_nonneg (hf _ _) (hk _ _)) (hp _)) (Finset.mem_compl.mpr hbS)).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ Sᶜ, f a (x a) * k (x a) (x b) *
      ∏ c ∈ S.erase a, f c (x c) * w x c) (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg
      (mul_nonneg (hf _ _) (hk _ _)) (hp _)) ha))
    rw [← Finset.mul_prod_erase S _ ha, hb]

theorem Nearest.sum_le (hw : Nearest k w) (hf : ∀ a t, 0 ≤ f a t) (hk : ∀ t u, 0 ≤ k t u)
    (hs : ∀ t u, k t u = k u t) (hΦ : 0 ≤ Φ)
    (h1 : ∀ a z, ∑ t ∈ box, f a t * k t z ≤ Φ)
    (h2 : ∀ a b, ∑ t ∈ box, ∑ u ∈ box, f a t * f b u * k t u ^ 2 ≤ Φ ^ 2)
    (S : Finset A) (y : A → X) :
    ∑ x ∈ free box S y, ∏ a ∈ S, f a (x a) * w x a ≤
      (2 * (Fintype.card A : ℝ) ^ 2 * Φ) ^ S.card := by
  let L := 2 * (Fintype.card A : ℝ) ^ 2 * Φ
  have hL : 0 ≤ L := by positivity
  induction hn : S.card using Nat.strong_induction_on generalizing S y with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have : free box ∅ y = {y} := by
        ext x
        simp [mem_free, funext_iff]
      simp [this]
    have hcard : S.card ≤ Fintype.card A := Finset.card_le_univ S
    have hA : (1 : ℝ) ≤ Fintype.card A := by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr hS)).trans hcard
    refine (Finset.sum_le_sum fun x _ => hw.split hf hk hs hS x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := free box S y)]
    have hb1 (a) (ha : a ∈ S) : ∑ x ∈ free box S y, ∑ b ∈ Sᶜ,
        f a (x a) * k (x a) (x b) * ∏ c ∈ S.erase a, f c (x c) * w x c ≤
        Fintype.card A * (Φ * L ^ (S.card - 1)) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul Sᶜ _ (Φ * L ^ (S.card - 1)) fun b hb => ?_).trans ?_
      · have hbS := Finset.mem_compl.mp hb
        have hba : b ≠ a := fun h => hbS (h ▸ ha)
        rw [sum_free ha]
        refine (Finset.sum_le_sum fun t _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (h1 a (y b)) (pow_nonneg hL _)))
        have hi := ih (S.erase a).card (Finset.card_lt_card (Finset.erase_ssubset ha))
          (S.erase a) (Function.update y a t) rfl
        rw [Finset.card_erase_of_mem ha] at hi
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hi (mul_nonneg (hf a t) (hk t (y b))))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx := (mem_free.mp hx).2
        rw [hx a (Finset.notMem_erase a S), hx b (fun h => hbS (Finset.mem_of_mem_erase h)),
          Function.update_self, Function.update_of_ne hba]
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
          (mul_nonneg hΦ (pow_nonneg hL _))
    have hb2 (a) (ha : a ∈ S) : ∑ x ∈ free box S y, ∑ b ∈ S.erase a,
        f a (x a) * f b (x b) * k (x a) (x b) ^ 2 *
          ∏ c ∈ (S.erase a).erase b, f c (x c) * w x c ≤
        Fintype.card A * (Φ ^ 2 * L ^ (S.card - 2)) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul (S.erase a) _ (Φ ^ 2 * L ^ (S.card - 2))
        fun b hb => ?_).trans ?_
      · have hba := Finset.ne_of_mem_erase hb
        rw [sum_free ha]
        simp_rw [sum_free hb]
        refine (Finset.sum_le_sum fun t _ => (Finset.sum_le_sum fun u _ => ?_).trans
          (Finset.sum_mul _ _ _).symm.le).trans ((Finset.sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (h2 a b) (pow_nonneg hL _)))
        have hc : ((S.erase a).erase b).card = S.card - 2 := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        have hi := ih ((S.erase a).erase b).card ((Finset.card_lt_card
          (Finset.erase_ssubset hb)).trans (Finset.card_lt_card (Finset.erase_ssubset ha)))
          ((S.erase a).erase b) (Function.update (Function.update y a t) b u) rfl
        rw [hc] at hi
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hi
          (mul_nonneg (mul_nonneg (hf a t) (hf b u)) (sq_nonneg (k t u))))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx := (mem_free.mp hx).2
        rw [hx b (Finset.notMem_erase b _), hx a (fun h => Finset.notMem_erase a S
          (Finset.mem_of_mem_erase h)), Function.update_self, Function.update_of_ne hba.symm,
          Function.update_self]
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hL _))
    have hsc : (S.card : ℝ) ≤ Fintype.card A := by exact_mod_cast hcard
    have hb3 := Finset.sum_le_card_nsmul S _ _ hb1
    rw [nsmul_eq_mul] at hb3
    have hb4 := hb3.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
    rcases Nat.lt_or_ge S.card 2 with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp
        (le_antisymm (Nat.le_of_lt_succ h) (Finset.card_pos.mpr hS))
      refine (add_le_of_nonpos_right (by simp)).trans (hb4.trans ?_)
      simp only [Finset.card_singleton, Nat.sub_self, pow_zero, mul_one, pow_one]
      nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hA)) hΦ]
    · have hb5 := Finset.sum_le_card_nsmul S _ _ hb2
      rw [nsmul_eq_mul] at hb5
      have hb6 := hb5.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
      refine (add_le_add hb4 hb6).trans ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm, show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, pow_succ]
      have hq : (Fintype.card A : ℝ) * (Fintype.card A * (Φ * L)) +
          Fintype.card A * (Fintype.card A * Φ ^ 2) ≤ L ^ 2 := by
        have h4 : (1 : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := one_le_pow₀ hA
        have h5 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ (Fintype.card A : ℝ) ^ 2 * Φ ^ 2 by positivity)
        have h6 : 0 ≤ (Fintype.card A : ℝ) ^ 2 * Φ ^ 2 * (Fintype.card A : ℝ) ^ 2 := by positivity
        simp only [L]
        nlinarith
      have hh := mul_le_mul_of_nonneg_right hq (pow_nonneg hL m)
      refine (le_of_eq ?_).trans (hh.trans_eq (pow_add L 2 m).symm)
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
