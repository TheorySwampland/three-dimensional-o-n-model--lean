module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Pass

/-! The mean of a label with its marks and a mirrored magnetic square: only the paths through
all marks count, the second formula of lemma four of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space tours)
open Tube (gap dist share)
open scoped Classical ENNReal

variable {α : ℝ} {H : ℕ → ℝ} {D b : ℕ} {V ι : Type} [Fintype V] {g : ℕ} {q : ι → ℕ} {s : V → ι} {r : V}

/-- The marks of one label with their charges. -/
def word (g : ℕ) (z : V → Cell) : Word := ⟨V, z, colour g z⟩

/-- The charges at the initial stage are all nonzero, so the labels have trace zero. -/
theorem colour_ne_zero (g : ℕ) (z : V → Cell) (v : V) : colour g z v ≠ 0 := by
  have h := Tube.load_charge (q := 3) le_rfl one_ne_zero (dist (side g) z) (Nat.zero_le _) v
  rw [Tube.load, sum_eq_single_of_mem v (mem_filter.mpr ⟨mem_univ _, (Tube.stage _ 0).refl _⟩)
    (fun u hu huv => absurd (Tube.stage_zero _ _ _ (mem_filter.mp hu).2).symm huv)] at h
  exact h

/-- The number of the permutations with the weights of their cycles. -/
def weights (V : Type) [Fintype V] : ℝ := ∑ σ : Equiv.Perm V, (3 / 2) ^ turns σ

theorem weights_ge (σ : Equiv.Perm V) : (3 / 2 : ℝ) ^ turns σ ≤ weights V :=
  single_le_sum (f := fun σ : Equiv.Perm V => (3 / 2 : ℝ) ^ turns σ)
    (fun _ _ => by positivity) (mem_univ σ)

theorem weights_nonneg : 0 ≤ weights V := sum_nonneg fun _ _ => by positivity

theorem mean_nonneg (T : Soup α H D b) (z : V → Cell) (c : V → ZMod 3) : 0 ≤ mean (T.mass g V) z c :=
  sum_nonneg fun σ _ => mul_nonneg (by positivity) (T.nonneg g V z σ)

theorem mean_le (T : Soup α H D b) {z : V → Cell} (hz : Apart z) (hD : ∀ v, z v ∈ cube D g)
    (c : V → ZMod 3) : mean (T.mass g V) z c ≤ weights V * |H (Fintype.card V)| *
      (side g ^ 3) ^ Fintype.card V * ∑ σ ∈ neutral c, ∏ v, near g (z v) (z (σ v)) := by
  rw [mean, mul_sum]
  refine sum_le_sum fun σ hσ => ?_
  have h1 := T.bound g V z σ hz hD (mem_filter.mp hσ).2.1
  rw [prod_mul_distrib, prod_const, card_univ] at h1
  have h2 : 0 ≤ ∏ v, near g (z v) (z (σ v)) := prod_nonneg fun _ _ => near_nonneg _ _ _
  have hs := side_pos g
  calc _ ≤ weights V * (|H (Fintype.card V)| * ((side g ^ 3) ^ Fintype.card V *
        ∏ v, near g (z v) (z (σ v)))) :=
        mul_le_mul (weights_ge σ) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity))) (T.nonneg g V z σ) weights_nonneg
    _ = _ := by ring

omit [Fintype V] in
theorem chain_map {l : List V} (hl : l.Nodup) {z : V → Cell} (hz : Apart z) :
    (l.map z).IsChain fun a b => 2 ≤ gap a b := by
  rw [List.isChain_map]
  exact (hl.imp fun h => hz _ _ h).isChain

/-- The sum of the paths of a magnetic square. -/
def across (g : ℕ) (Q : Square) (l : List Cell) : ℝ≥0∞ :=
  ∑ k, passage g (fun u => ENNReal.ofReal (Q.first k u)) (fun u => ENNReal.ofReal (Q.second k u)) l

omit [Fintype V] in
theorem across_le {Q : Square} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M) {l : List V} (hl : l.Nodup) (h0 : l ≠ [])
    {z : V → Cell} (hz : Apart z) : across g Q (l.map z) ≤ ENNReal.ofReal (Q.card *
      ((2 * side g ^ 3) ^ l.length * travel (dist (side g) z) l * (M * M))) := by
  match l, h0 with
  | v :: l, _ =>
    have h1 := chain_map hl hz
    rw [List.map_cons] at h1
    have h2 : 0 ≤ (2 * side g ^ 3) ^ (v :: l).length * travel (dist (side g) z) (v :: l) * (M * M) := by
      rw [← haul_travel]
      have := side_pos g
      exact mul_nonneg (mul_nonneg (by positivity) (haul_nonneg _ _ _)) (mul_nonneg hM hM)
    rw [across, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (sum_le_sum fun k _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul])
    rw [List.map_cons]
    refine (passage_le hM hM (fun u => ENNReal.ofReal_le_ofReal (hQ k u).1)
      (fun u => ENNReal.ofReal_le_ofReal (hQ k u).2) (z v) (l.map z) h1).trans_eq ?_
    rw [haul_travel, List.length_map, List.length_cons]

theorem prod_pace (T : Soup α H D b) (h1 : ∀ v, 1 ≤ q (s v)) (h2 : ∀ v, 2 * q (s v) ≤ g) :
    (∏ v ∈ univ.erase r, pace α q s v) * (side g ^ 3) ^ Fintype.card V ≤
      side g ^ 3 * ((α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) * shares g (fun v => q (s v)) r) := by
  have hcard : Fintype.card V = (univ.erase r : Finset V).card + 1 := by
    rw [card_erase_of_mem (mem_univ r), card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hs := side_pos g
  have h3 : ∏ v ∈ univ.erase r, (pace α q s v * side g ^ 3) ≤ ∏ v ∈ univ.erase r,
      ((α * Real.log 2)⁻¹ * share (side g) (2 ^ (g - 2 * q (s v))) (q (s v))) :=
    prod_le_prod₀ (fun v _ => mul_nonneg (pace_nonneg T.pos q s v) (by positivity))
      fun v _ => pace_le T.pos (h1 v) (h2 v)
  rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_const] at h3
  rw [hcard, pow_succ, Nat.add_sub_cancel, shares]
  calc _ = side g ^ 3 * ((∏ v ∈ univ.erase r, pace α q s v) *
        (side g ^ 3) ^ (univ.erase r : Finset V).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The constant of the paths which miss a mark. -/
def miss (α : ℝ) (H : ℕ → ℝ) (Q : Square) (M : ℝ) (l : List V) : ℝ :=
  Q.card * (M * M) * 2 ^ l.length * (weights {v // v ∉ l} * |H (Fintype.card {v // v ∉ l})|) *
    (α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) *
      ((univ : Finset (Equiv.Perm {v // v ∉ l})).card * trees V)

theorem card_rest {l : List V} (hl : l.Nodup) : l.length + Fintype.card {v // v ∉ l} = Fintype.card V := by
  have h1 : Fintype.card {v // v ∈ l} = l.length := by
    rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
    congr 1
    ext v
    simp
  have h2 := Fintype.card_subtype_compl fun v => v ∈ l
  have h3 := Fintype.card_subtype_le fun v => v ∈ l
  omega

/-- The paths which miss a mark. -/
theorem miss_le (T : Soup α H D b) {Q : Square} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M) {l : List V} (hl : l.Nodup) (h0 : l ≠ [])
    {v₀ : V} (hv₀ : v₀ ∉ l) {a a' : ℕ} (ha : 1 ≤ a) (hq : ∀ v, a ≤ q (s v) ∧ q (s v) ≤ a')
    (haa : a ≤ a') (hg : 2 * a' ≤ g) {x₀ : Cell}
    (hD : ∀ z ∈ spots g (fun v => q (s v)) r x₀, ∀ v, z v ∈ cube D g) :
    ∑ z ∈ spots g (fun v => q (s v)) r x₀, (if Apart z then (∏ v ∈ univ.erase r, pace α q s v) *
      ((across g Q (l.map z)).toReal * mean (T.mass g {v // v ∉ l}) (fun v => z v)
        fun v => colour g z v) else 0) ≤ side g ^ 3 * (miss α H Q M l * loss a a') := by
  have hs := side_pos g
  set C : ℝ := Q.card * (M * M) * 2 ^ l.length * (weights {v // v ∉ l} *
    |H (Fintype.card {v // v ∉ l})|) with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM hM))
    (by positivity)) (mul_nonneg weights_nonneg (abs_nonneg _))
  let G (σ : Equiv.Perm {v // v ∉ l}) (z : V → Cell) : ℝ :=
    if Apart z ∧ Quiet σ (fun v => colour g z v.val) then
      travel (dist (side g) z) l * ∏ v : {v // v ∉ l}, (dist (side g) z v (σ v))⁻¹ else 0
  have hd (z : V → Cell) (u v : V) : 0 ≤ dist (side g) z u v := mul_nonneg hs.le (Nat.cast_nonneg _)
  have htr (z : V → Cell) : 0 ≤ travel (dist (side g) z) l := by
    match l, h0 with
    | v :: l, _ => rw [← haul_travel]; exact haul_nonneg _ _ _
  have hG (σ : Equiv.Perm {v // v ∉ l}) (z : V → Cell) : 0 ≤ G σ z := by
    simp only [G]
    split_ifs
    · exact mul_nonneg (htr z) (prod_nonneg fun v _ => inv_nonneg.mpr (hd z _ _))
    · exact le_rfl
  set P := ∏ v ∈ univ.erase r, pace α q s v with hP
  have hP0 : 0 ≤ P := prod_nonneg fun v _ => pace_nonneg T.pos q s v
  set N := (univ : Finset (Equiv.Perm {v // v ∉ l})).filter fun σ => ∀ v, σ v ≠ v with hN
  have h1 (z) (hz : z ∈ spots g (fun v => q (s v)) r x₀) : (if Apart z then P *
      ((across g Q (l.map z)).toReal * mean (T.mass g {v // v ∉ l}) (fun v => z v)
        fun v => colour g z v) else 0) ≤ P * (side g ^ 3) ^ Fintype.card V * C * ∑ σ ∈ N, G σ z := by
    split_ifs with hap
    · have h2 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
        (by positivity) (htr z)) (mul_nonneg hM hM))) (across_le (g := g) hM hQ hl h0 hap)
      have h3 := mean_le T (g := g) (z := fun v : {v // v ∉ l} => z v)
        (fun u v huv => hap u v fun h => huv (Subtype.ext h)) (fun v => hD z hz v)
        (fun v => colour g z v)
      have h4 : ∑ σ ∈ neutral fun v : {v // v ∉ l} => colour g z v.val,
          travel (dist (side g) z) l * ∏ v, near g (z v.val) (z (σ v).val) = ∑ σ ∈ N, G σ z := by
        simp only [G, hap, true_and]
        rw [← sum_filter]
        exact sum_congr (by ext σ; simp [neutral, N]) fun σ _ => rfl
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (mean_nonneg T _ _) (mul_nonneg
        (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (htr z)) (mul_nonneg hM hM)))) hP0).trans_eq ?_
      rw [← h4, ← mul_sum, ← card_rest hl, pow_add, mul_pow, hC]
      ring
    · exact mul_nonneg (mul_nonneg (mul_nonneg hP0 (by positivity)) hC0) (sum_nonneg fun σ _ => hG σ z)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm]
  have h5 : shares g (fun v => q (s v)) r * ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x₀, G σ z ≤
      (univ : Finset (Equiv.Perm {v // v ∉ l})).card * (trees V * loss a a') := by
    rw [mul_sum]
    refine (sum_le_card_nsmul N _ (trees V * loss a a') fun σ hσ => open_sum ha hq haa hg hl h0
      (mem_filter.mp hσ).2 hv₀ r x₀).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
      (mul_nonneg trees_nonneg (loss_nonneg haa))
  have h6 := prod_pace (r := r) T (fun v => ha.trans (hq v).1)
    fun v => (Nat.mul_le_mul_left 2 (hq v).2).trans hg
  have hS0 : 0 ≤ ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x₀, G σ z :=
    sum_nonneg fun σ _ => sum_nonneg fun z _ => hG σ z
  have hl2 := Real.log_pos one_lt_two
  have hα := T.pos
  calc _ ≤ side g ^ 3 * ((α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) * shares g (fun v => q (s v)) r) *
        C * ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x₀, G σ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hC0) hS0
    _ = side g ^ 3 * (α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) * C *
        (shares g (fun v => q (s v)) r * ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x₀, G σ z) := by ring
    _ ≤ side g ^ 3 * (α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) * C *
        ((univ : Finset (Equiv.Perm {v // v ∉ l})).card * (trees V * loss a a')) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by rw [miss, hC]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
