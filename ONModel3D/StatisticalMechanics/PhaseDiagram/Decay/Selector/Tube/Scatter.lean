module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Path
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Discrete

/-! The edges of a permutation between the copies of one label in thin tubes,
non-gaussianity/plateau/prism.md and lemma four of decay-vanish.md, section five. The sum over
the places of the copies is bounded, and it is small unless all copies lie on one path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset MeasureTheory
open scoped Classical ENNReal

variable {V : Type*} [Fintype V] {nx : V → Option V}

/-- The distances of the places in units of the scale. -/
def dist (ρ : ℝ) (z : V → Fin 3 → ℤ) (a b : V) : ℝ := ρ * gap (z a) (z b)

/-- Different places, and no component at any stage is closed under the permutation. -/
structure Good (ρ : ℝ) (nx : V → Option V) (z : V → Fin 3 → ℤ) : Prop where
  injective : Function.Injective z
  open_ : ∀ k ≤ Fintype.card (V × V), ∀ i,
    degree nx (part (dist ρ z) k i) + 1 ≤ (part (dist ρ z) k i).card

/-- The mass of one site of a tube, up to the coefficient of the chain. -/
def share (ρ : ℝ) (p n : ℕ) : ℝ := ρ / ((p : ℝ) ^ 2 * (n + 1))

/-- The number of trees. -/
def forest (V : Type*) [Fintype V] : ℝ := count (Fintype.card (V × V)) (univ : Finset V)

/-- The tubes of the copies. -/
structure Setting (s : V → Fin 3 → Finset ℤ) (p n : V → ℕ) (ρ A M : ℝ) (P l : ℕ) : Prop where
  tube : ∀ v, IsTube (s v) (p v) (n v)
  scale : 0 < ρ
  log : 0 < A
  log_le : ∀ v, A ≤ n v + 1
  width : 1 ≤ P
  width_le : ∀ v, P ≤ p v
  small : M ≤ 1
  reach : ρ * (2 ^ l * P) ≤ M

variable {s : V → Fin 3 → Finset ℤ} {p n : V → ℕ} {ρ A M : ℝ} {P l : ℕ}

omit [Fintype V] in
theorem Setting.share_pos (h : Setting s p n ρ A M P l) (v : V) : 0 < share ρ (p v) (n v) := by
  have h1 : (0 : ℝ) < p v := by exact_mod_cast (h.tube v).pos
  have := h.scale
  rw [share]
  positivity

/-- The sum of one family of trees over the places of the copies. -/
theorem trees_sum (h : Setting s p n ρ A M P l) (r : V) (x : V → Fin 3 → ℤ) (j : ℕ) :
    (∏ v ∈ univ.erase r, share ρ (p v) (n v)) *
      ∑ z ∈ places (fun v => Fintype.piFinset (s v)) (univ.erase r) x,
        trees (fun a b => heavy ρ A P j (gap (z a) (z b))) (Fintype.card (V × V)) univ ≤
      forest V * 600 ^ (Fintype.card V - 1) := by
  have hw (a b : Fin 3 → ℤ) : 0 ≤ heavy ρ A P j (gap a b) :=
    (inv_nonneg.mpr (mul_nonneg h.scale.le (Nat.cast_nonneg _))).trans (heavy_ge h.scale h.log.le _ _ _)
  let κ (a b : Fin 3 → ℤ) : ℝ≥0∞ := ENNReal.ofReal (heavy ρ A P j (gap a b))
  let c (v : V) : ℝ≥0∞ := ENNReal.ofReal (share ρ (p v) (n v))
  have hc (v : V) : Fact (c v ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hκ : Measurable (Function.uncurry κ) := measurable_of_countable _
  have hK (v : V) (y : Fin 3 → ℤ) :
      ∫⁻ y', κ y y' ∂points (c v) (Fintype.piFinset (s v)) ≤ 600 := by
    rw [lintegral_points, ← ENNReal.ofReal_sum_of_nonneg fun y' _ => hw y y',
      ← ENNReal.ofReal_mul (h.share_pos v).le]
    have h1 := mul_le_mul_of_nonneg_left (heavy_sum (h.tube v) y h.scale (h.log_le v) h.width
      (h.width_le v) j) (h.share_pos v).le
    have h2 : (0 : ℝ) < p v := by exact_mod_cast (h.tube v).pos
    have h3 : share ρ (p v) (n v) * (ρ⁻¹ * (600 * (n v + 1) * (p v : ℝ) ^ 2)) = 600 := by
      have := h.scale.ne'
      rw [share]
      field_simp
    rw [h3] at h1
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by norm_num)
  have h1 := planted_le (V := V) hκ (fun a b => by simp only [κ, gap_comm]) hK
    (Fintype.card (V × V)) (mem_univ r) x
  rw [lmarginal_points (measurable_planted hκ _ _), prod_const, card_erase_of_mem (mem_univ r),
    card_univ] at h1
  have h2 (z : V → Fin 3 → ℤ) : planted κ (Fintype.card (V × V)) univ z = ENNReal.ofReal
      (trees (fun a b => heavy ρ A P j (gap (z a) (z b))) (Fintype.card (V × V)) univ) :=
    (ofReal_trees (fun a b => hw _ _) _ _).symm
  simp only [h2] at h1
  have h0 (z : V → Fin 3 → ℤ) := trees_nonneg (w := fun a b => heavy ρ A P j (gap (z a) (z b)))
    (fun a b => hw _ _) (Fintype.card (V × V)) (univ : Finset V)
  rw [← ENNReal.ofReal_prod_of_nonneg fun v _ => (h.share_pos v).le,
    ← ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z,
    ← ENNReal.ofReal_mul (prod_nonneg fun v _ => (h.share_pos v).le)] at h1
  refine (ENNReal.ofReal_le_ofReal_iff (by rw [forest]; positivity)).mp (h1.trans_eq ?_)
  rw [ENNReal.ofReal_mul (by rw [forest]; positivity), forest, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

omit [Fintype V] in
theorem Setting.pays (h : Setting s p n ρ A M P l) {z : V → Fin 3 → ℤ} (hz : Function.Injective z)
    (hl : ∀ a b, gap (z a) (z b) < 2 ^ l * P) :
    Pays (range (l + 1)) (fun j a b => heavy ρ A P j (gap (z a) (z b))) (2 / A ^ 2) (dist ρ z) where
  symm a b := by rw [dist, dist, gap_comm]
  pos a b hab := mul_pos h.scale (by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => hab (hz (gap_eq_zero.mp h0)))
  zero a := by rw [dist, gap_eq_zero.mpr rfl, Nat.cast_zero, mul_zero]
  small := by have := h.log; positivity
  larger j a b := heavy_ge h.scale h.log.le P j _
  turn j a b := by rw [gap_comm]
  gain a b a' b' hab _ hle := by
    have h1 : 1 ≤ gap (z a) (z b) := Nat.pos_of_ne_zero fun h0 => hab (hz (gap_eq_zero.mp h0))
    refine heavy_gain h.scale h.log h.width h1 ?_ (hl a b)
    exact_mod_cast le_of_mul_le_mul_left hle h.scale

/-- The sum over the places of the copies: bounded, and small unless all lie on one path. -/
theorem weight_sum (h : Setting s p n ρ A M P l) (hne : ∀ i, nx i ≠ some i) (r : V)
    (x : V → Fin 3 → ℤ) (hl : ∀ z ∈ places (fun v => Fintype.piFinset (s v)) (univ.erase r) x,
      ∀ a b, gap (z a) (z b) < 2 ^ l * P) :
    (∏ v ∈ univ.erase r, share ρ (p v) (n v)) *
        ∑ z ∈ places (fun v => Fintype.piFinset (s v)) (univ.erase r) x,
          (if Good ρ nx z then weight (dist ρ z) nx univ else 0) ≤
        forest V * 600 ^ (Fintype.card V - 1) ∧
      (¬ Tight nx univ → (∏ v ∈ univ.erase r, share ρ (p v) (n v)) *
        ∑ z ∈ places (fun v => Fintype.piFinset (s v)) (univ.erase r) x,
          (if Good ρ nx z then weight (dist ρ z) nx univ else 0) ≤
        forest V * 600 ^ (Fintype.card V - 1) * (M + 2 * (l + 1) / A ^ 2)) := by
  have : Nonempty V := ⟨r⟩
  set S := places (fun v => Fintype.piFinset (s v)) (univ.erase r) x
  set c := ∏ v ∈ univ.erase r, share ρ (p v) (n v)
  have hc : 0 ≤ c := prod_nonneg fun v _ => (h.share_pos v).le
  let T (j : ℕ) (z : V → Fin 3 → ℤ) : ℝ :=
    trees (fun a b => heavy ρ A P j (gap (z a) (z b))) (Fintype.card (V × V)) univ
  have hw (j : ℕ) (a b : Fin 3 → ℤ) : 0 ≤ heavy ρ A P j (gap a b) :=
    (inv_nonneg.mpr (mul_nonneg h.scale.le (Nat.cast_nonneg _))).trans (heavy_ge h.scale h.log.le _ _ _)
  have hT (j : ℕ) (z : V → Fin 3 → ℤ) : 0 ≤ T j z := trees_nonneg (fun a b => hw j _ _) _ _
  have hM0 : 0 ≤ M := (by have := h.scale; positivity : 0 ≤ ρ * (2 ^ l * P)).trans h.reach
  have hA := h.log
  have key (z) (hz : z ∈ S) (hg : Good ρ nx z) : weight (dist ρ z) nx univ ≤ T 0 z ∧
      (Tight nx univ ∨ weight (dist ρ z) nx univ ≤ T 0 z * M +
        2 / A ^ 2 * ∑ j ∈ range (l + 1), T j z) := by
    have h1 := weight_le (h.pays hg.injective (hl z hz)) hne hg.open_ (M := M) (fun a b => ?_) h.small
    · have h2 : trees (inverse (dist ρ z)) (Fintype.card (V × V)) univ ≤ T 0 z :=
        trees_mono (fun a b => inv_nonneg.mpr (mul_nonneg h.scale.le (Nat.cast_nonneg _)))
          (fun a b => heavy_ge h.scale h.log.le P 0 _) _ _
      exact ⟨h1.1.trans h2, h1.2.imp id fun h3 => h3.trans
        (add_le_add_left (mul_le_mul_of_nonneg_right h2 hM0) _)⟩
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ h.scale.le) h.reach
      exact_mod_cast (hl z hz a b).le
  have hsum (j : ℕ) : c * ∑ z ∈ S, T j z ≤ forest V * 600 ^ (Fintype.card V - 1) := trees_sum h r x j
  refine ⟨(mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) hc).trans (hsum 0), fun hn => ?_⟩
  · split_ifs with hg
    exacts [(key z hz hg).1, hT 0 z]
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun z => T 0 z * M +
      2 / A ^ 2 * ∑ j ∈ range (l + 1), T j z) fun z hz => ?_) hc).trans ?_
    · split_ifs with hg
      · exact (key z hz hg).2.resolve_left hn
      · exact add_nonneg (mul_nonneg (hT 0 z) hM0) (mul_nonneg (by positivity)
          (sum_nonneg fun j _ => hT j z))
    · rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_comm]
      set F := forest V * 600 ^ (Fintype.card V - 1)
      have h3 : c * ∑ j ∈ range (l + 1), ∑ z ∈ S, T j z ≤ (l + 1) * F := by
        rw [mul_sum]
        refine (sum_le_sum fun j _ => hsum j).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
      have h4 := mul_le_mul_of_nonneg_right (hsum 0) hM0
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / A ^ 2)
      calc _ = c * (∑ z ∈ S, T 0 z) * M +
            2 / A ^ 2 * (c * ∑ j ∈ range (l + 1), ∑ z ∈ S, T j z) := by ring
        _ ≤ F * M + 2 / A ^ 2 * ((l + 1) * F) := add_le_add h4 h5
        _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
