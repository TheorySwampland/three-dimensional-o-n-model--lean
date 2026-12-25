module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Fan

/-! The mean of a fat mark with the mirror image of another one is the sum over the circles
through all marks, up to a small error, the first formula of lemma four of decay-vanish.md,
section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (gap dist)
open scoped Classical

variable {α : ℝ} {H : ℕ → ℝ} {D b : ℕ} {V W ι : Type} [Fintype V] [Fintype W] {g : ℕ} {q : ι → ℕ}
  {s : V → ι} {s' : W → ι} {r : V} {r' : W}

/-- The weights of the marks of both labels. -/
def paces (α : ℝ) (q : ι → ℕ) (s : V → ι) (r : V) (s' : W → ι) (r' : W) : ℝ :=
  (∏ v ∈ univ.erase r, pace α q s v) * ∏ v ∈ univ.erase r', pace α q s' v

/-- The mean of the fat mark at one cell with the mirror image of the one at another cell. -/
def twin (T : Soup α H D b) (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (s' : W → ι) (r' : W)
    (x x' : Cell) : ℝ :=
  ∑ z ∈ spots g (fun v => q (s v)) r x, ∑ z' ∈ spots g (fun v => q (s' v)) r' x',
    if Apart z ∧ Apart z' then paces α q s r s' r' * mirrored T.mass g (word g z) (word g z') else 0

/-- The circles through the marks of both labels. -/
def loops (T : Soup α H D b) (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (s' : W → ι) (r' : W)
    (x x' : Cell) : ℝ :=
  ∑ z ∈ spots g (fun v => q (s v)) r x, ∑ z' ∈ spots g (fun v => q (s' v)) r' x',
    if Apart z ∧ Apart z' then paces α q s r s' r' *
      circle (T.mass g (V ⊕ W)) (Sum.elim z fun v => mirror (z' v)) else 0

/-- The constant of the permutations with several cycles. -/
def splits (α : ℝ) (H : ℕ → ℝ) (K : ℝ) (V W : Type) [Fintype V] [Fintype W] : ℝ :=
  weights (V ⊕ W) * |H (Fintype.card (V ⊕ W))| * ((α * Real.log 2)⁻¹ ^ (Fintype.card V - 1) *
    (α * Real.log 2)⁻¹ ^ (Fintype.card W - 1)) * ((univ : Finset (Equiv.Perm (V ⊕ W))).card *
      (K ^ (Fintype.card V + Fintype.card W) * (trees V * trees W)))

theorem mirrored_split (T : Soup α H D b) [Nonempty V] [Nonempty W] (z : V → Cell) (z' : W → Cell) :
    mirrored T.mass g (word g z) (word g z') - 3 / 2 * circle (T.mass g (V ⊕ W))
      (Sum.elim z fun v => mirror (z' v)) =
    ∑ σ ∈ mixed (Sum.elim (colour g z) fun v => -colour g z' v), (3 / 2) ^ turns σ *
      T.mass g (V ⊕ W) (Sum.elim z fun v => mirror (z' v)) σ := by
  have hnt : Nontrivial (V ⊕ W) := ⟨.inl (Classical.arbitrary V), .inr (Classical.arbitrary W), by simp⟩
  have hc : ∑ u, Sum.elim (colour g z) (fun v => -colour g z' v) u = 0 := by
    rw [Fintype.sum_sum_type]
    simp [sum_neg_distrib, sum_colour]
  exact mean_split hc _ _

/-- Only the circles through all marks count. -/
theorem twin_near (T : Soup α H D b) {a a' : ℕ} (ha : 1 ≤ a) (hq : ∀ v, a ≤ q (s v) ∧ q (s v) ≤ a')
    (hq' : ∀ v, a ≤ q (s' v) ∧ q (s' v) ≤ a') (haa : a ≤ a') (hg : 2 * a' ≤ g) {x x' : Cell} {K : ℝ}
    (hK : 1 ≤ K) (hcross : ∀ y ∈ tube g a x, ∀ y' ∈ tube g a (mirror x'), near g y y' ≤ K)
    (hap : ∀ y ∈ tube g a x, ∀ y' ∈ tube g a (mirror x'), 2 ≤ gap y y')
    (hD : ∀ y ∈ tube g a x, y ∈ cube D g) (hD' : ∀ y ∈ tube g a (mirror x'), y ∈ cube D g) :
    |twin T g q s r s' r' x x' - 3 / 2 * loops T g q s r s' r' x x'| ≤
      side g ^ 6 * (splits α H K V W * loss a a') := by
  have hV : Nonempty V := ⟨r⟩
  have hW : Nonempty W := ⟨r'⟩
  have hs := side_pos g
  have hα := T.pos
  have hl2 := Real.log_pos one_lt_two
  set C := weights (V ⊕ W) * |H (Fintype.card (V ⊕ W))| with hC
  have hC0 : 0 ≤ C := mul_nonneg weights_nonneg (abs_nonneg _)
  set P := paces α q s r s' r' with hP
  have hP0 : 0 ≤ P := mul_nonneg (prod_nonneg fun v _ => pace_nonneg hα q s v)
    (prod_nonneg fun v _ => pace_nonneg hα q s' v)
  let N := (univ : Finset (Equiv.Perm (V ⊕ W))).filter fun σ => (∀ u, σ u ≠ u) ∧
    ¬ ∀ u v, σ.SameCycle u v
  let G (σ : Equiv.Perm (V ⊕ W)) (z : V → Cell) (z' : W → Cell) : ℝ :=
    if Apart z ∧ Apart z' ∧ Quiet σ (Sum.elim (colour g z) fun v => -colour g z' v) then
      ∏ u, (side g * gap (Sum.elim z z' u) (Sum.elim z z' (σ u)))⁻¹ else 0
  have hG (σ z z') : 0 ≤ G σ z z' := by
    simp only [G]
    split_ifs
    · exact prod_nonneg fun _ _ => near_nonneg g _ _
    · exact le_rfl
  have hwq (v : V) : a ≤ q (s v) := (hq v).1
  have hwq' (v : W) : a ≤ q (s' v) := (hq' v).1
  -- the difference for one choice of the places
  have h1 (z) (hz : z ∈ spots g (fun v => q (s v)) r x) (z')
      (hz' : z' ∈ spots g (fun v => q (s' v)) r' x') :
      |(if Apart z ∧ Apart z' then P * mirrored T.mass g (word g z) (word g z') else 0) -
        3 / 2 * (if Apart z ∧ Apart z' then P * circle (T.mass g (V ⊕ W))
          (Sum.elim z fun v => mirror (z' v)) else 0)| ≤
        P * (side g ^ 3) ^ Fintype.card (V ⊕ W) * C * ∑ σ ∈ N, G σ z fun v => mirror (z' v) := by
    have hR : 0 ≤ P * (side g ^ 3) ^ Fintype.card (V ⊕ W) * C * ∑ σ ∈ N, G σ z fun v => mirror (z' v) :=
      mul_nonneg (mul_nonneg (mul_nonneg hP0 (by positivity)) hC0) (sum_nonneg fun σ _ => hG σ _ _)
    split_ifs with hz2
    · set Z : V ⊕ W → Cell := Sum.elim z fun v => mirror (z' v) with hZ
      have hm := spots_mirror hz'
      have hin (v : V) : z v ∈ tube g a x := tube_mono (hwq v) (spots_tube hz v)
      have hin' (v : W) : mirror (z' v) ∈ tube g a (mirror x') := tube_mono (hwq' v) (spots_tube hm v)
      have hZa : Apart Z := by
        rintro (u | u) (v | v) huv
        · exact hz2.1 u v fun h => huv (by rw [h])
        · exact hap _ (hin u) _ (hin' v)
        · rw [Tube.gap_comm]; exact hap _ (hin v) _ (hin' u)
        · exact apart_mirror.mpr hz2.2 u v fun h => huv (by rw [h])
      have hZD (u : V ⊕ W) : Z u ∈ cube D g := by
        rcases u with u | u
        exacts [hD _ (hin u), hD' _ (hin' u)]
      rw [mul_left_comm (3 / 2), ← mul_sub, mirrored_split T, abs_mul, abs_of_nonneg hP0,
        abs_of_nonneg (sum_nonneg fun σ _ => mul_nonneg (by positivity) (T.nonneg g _ Z σ))]
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hP0
      have h2 (σ : Equiv.Perm (V ⊕ W)) (hσ : ∀ u, σ u ≠ u) : (3 / 2) ^ turns σ *
          T.mass g (V ⊕ W) Z σ ≤ (side g ^ 3) ^ Fintype.card (V ⊕ W) * C *
            ∏ u, (side g * gap (Z u) (Z (σ u)))⁻¹ := by
        have h3 := T.bound g (V ⊕ W) Z σ hZa hZD hσ
        rw [prod_mul_distrib, prod_const, card_univ] at h3
        have h4 : 0 ≤ ∏ u, near g (Z u) (Z (σ u)) := prod_nonneg fun _ _ => near_nonneg _ _ _
        calc _ ≤ weights (V ⊕ W) * (|H (Fintype.card (V ⊕ W))| * ((side g ^ 3) ^ Fintype.card (V ⊕ W) *
              ∏ u, near g (Z u) (Z (σ u)))) :=
              mul_le_mul (weights_ge σ) (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
                (by positivity))) (T.nonneg g _ Z σ) weights_nonneg
          _ = _ := by simp only [near, C]; ring
      rw [← mul_assoc, mul_sum]
      have h5 : ∀ σ ∈ mixed (Sum.elim (colour g z) fun v => -colour g z' v),
          σ ∈ N ∧ (3 / 2) ^ turns σ * T.mass g (V ⊕ W) Z σ ≤
            (side g ^ 3) ^ Fintype.card (V ⊕ W) * C * G σ z fun v => mirror (z' v) := fun σ hσ => by
        obtain ⟨h8, h9, h7⟩ := mixed_mem hσ
        refine ⟨mem_filter.mpr ⟨mem_univ _, h8, h7⟩, (h2 σ h8).trans_eq ?_⟩
        have h10 : Apart z ∧ Apart (fun v => mirror (z' v)) ∧ Quiet σ (Sum.elim (colour g z)
            fun v => -colour g (fun v => mirror (z' v)) v) :=
          ⟨hz2.1, apart_mirror.mpr hz2.2, by rw [colour_mirror]; exact h9⟩
        simp only [G]
        rw [ite_eq_left h10]
      refine (sum_le_sum fun σ hσ => (h5 σ hσ).2).trans
        (sum_le_sum_of_subset_of_nonneg (fun σ hσ => (h5 σ hσ).1) fun σ _ _ =>
          mul_nonneg (mul_nonneg (by positivity) hC0) (hG σ _ _))
    · simpa using hR
  rw [twin, loops, mul_sum, ← sum_sub_distrib]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z hz => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun z' hz' => h1 z hz z' hz')).trans ?_)
  have hcard : Fintype.card (V ⊕ W) = Fintype.card V + Fintype.card W := Fintype.card_sum
  set c := (α * Real.log 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hg' (v : ℕ) (hv : v ≤ a') : 2 * v ≤ g := (Nat.mul_le_mul_left 2 hv).trans hg
  have h6 := prod_pace (r := r) T (fun v => ha.trans (hq v).1) fun v => hg' _ (hq v).2
  have h7 := prod_pace (r := r') T (fun v => ha.trans (hq' v).1) fun v => hg' _ (hq' v).2
  have h8 : P * (side g ^ 3) ^ Fintype.card (V ⊕ W) ≤ side g ^ 6 *
      (c ^ (Fintype.card V - 1) * c ^ (Fintype.card W - 1)) *
        (shares g (fun v => q (s v)) r * shares g (fun v => q (s' v)) r') := by
    rw [hcard, pow_add, hP, paces]
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul h6 h7 (mul_nonneg (prod_nonneg fun v _ =>
      pace_nonneg hα q s' v) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (shares_nonneg _ _ _)))).trans_eq (by ring))
  have h9 : ∑ z ∈ spots g (fun v => q (s v)) r x, ∑ z' ∈ spots g (fun v => q (s' v)) r' x',
      ∑ σ ∈ N, G σ z (fun v => mirror (z' v)) = ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x,
        ∑ z' ∈ spots g (fun v => q (s' v)) r' (mirror x'), G σ z z' := by
    refine Eq.trans (sum_congr rfl fun z _ => ?_) sum_comm
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_mirror fun z' => G σ z z'
  simp only [← mul_sum]
  rw [h9]
  set Y := ∑ σ ∈ N, ∑ z ∈ spots g (fun v => q (s v)) r x,
    ∑ z' ∈ spots g (fun v => q (s' v)) r' (mirror x'), G σ z z' with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun σ _ => sum_nonneg fun z _ => sum_nonneg fun z' _ => hG σ z z'
  have h10 : shares g (fun v => q (s v)) r * shares g (fun v => q (s' v)) r' * Y ≤
      (univ : Finset (Equiv.Perm (V ⊕ W))).card * (K ^ (Fintype.card V + Fintype.card W) *
        (trees V * trees W * loss a a')) := by
    rw [hY, mul_sum]
    refine (sum_le_card_nsmul N _ _ fun σ hσ => closed_sum ha hq hq' haa hg
      (mem_filter.mp hσ).2.1 (mem_filter.mp hσ).2.2 r r' x (mirror x') hK hcross).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (mul_nonneg
      (by positivity) (mul_nonneg (mul_nonneg trees_nonneg trees_nonneg) (loss_nonneg haa)))
  calc _ ≤ side g ^ 6 * (c ^ (Fintype.card V - 1) * c ^ (Fintype.card W - 1)) *
        (shares g (fun v => q (s v)) r * shares g (fun v => q (s' v)) r') * C * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hC0) hY0
    _ = side g ^ 6 * (c ^ (Fintype.card V - 1) * c ^ (Fintype.card W - 1)) * C *
        (shares g (fun v => q (s v)) r * shares g (fun v => q (s' v)) r' * Y) := by ring
    _ ≤ side g ^ 6 * (c ^ (Fintype.card V - 1) * c ^ (Fintype.card W - 1)) * C *
        ((univ : Finset (Equiv.Perm (V ⊕ W))).card * (K ^ (Fintype.card V + Fintype.card W) *
          (trees V * trees W * loss a a'))) := mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = _ := by rw [splits]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
