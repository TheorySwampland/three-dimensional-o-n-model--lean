module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Chain

/-! A chain of destination windows entirely inside the strip. Its
ordinary row comparison uses only the original upper bound on the
full cell, short responses on intact balls, and the ordinary lower
bound on the original cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge (response response_mono response_nonneg row Entered)
open NonGaussian.Bridge.Prediction (region region_mono mem_region)
open NonGaussian.Height (point)
open NonGaussian.Height.Wave (Space)
open NonGaussian.Height.Normal (Form)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Critical (mem_box_norm)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (loc : I → Site) (P : Site → I) (c : Space) (C : Finset I)

structure Cell (s : ℕ) : Prop where
  inside : ∀ i, ‖point (loc i)-c‖ ≤ (s:ℝ)/4 → i ∈ C
  right : ∀ x : Site, ‖point x-c‖ ≤ (s:ℝ)/4 → loc (P x) = x
  volume : (C.card:ℝ) ≤ 27 * (s:ℝ)^3

structure Bounds (s B r : ℕ) (m U : ℝ) : Prop where
  clock : ∀ i ∈ C, q i = 1
  lower : ∀ i ∈ C, ∀ j ∈ C, m ≤ response g q i j
  upper : ∀ i ∈ C, total g q i C ≤ U * C.card
  short : ∀ z : Site, ∀ u, 0 ≤ u → u ≤ q →
    (∀ x ∈ region z (B*r), ‖point x-c‖ ≤ (s:ℝ)/4 ∧ u (P x) = 1) →
      ∀ x ∈ region z (2*r), ∀ y ∈ region z (2*r), m ≤ response g u (P x) (P y)

def block (P : Site → I) (c v : Space) (s n r j : ℕ) : Finset I :=
  (region (node c v s n j) r).image P

variable {g q loc P c C} {α K m U : ℝ} {v : Space} {A : Form}
    {s r n k B j : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem lifted (h : Room α K s k B n r) (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ 1)
    (he : A v = 0) (hj : j ≤ n) (hc : Cell loc P c C s) {x : Site}
    (hx : x ∈ region (node c v s n j) (B*r)) :
    loc (P x) = x ∧ tube loc c A α s (P x) ∧ P x ∈ C := by
  have hh := h.inside hA he hv hj hx
  have heq := hc.right x hh.1
  exact ⟨heq,by rw [tube,heq]; exact hh,hc.inside _ (by rw [heq]; exact hh.1)⟩

omit [Fintype I] in
theorem members (h : Room α K s k B n r) (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ 1)
    (he : A v = 0) (hj : j ≤ n) (hc : Cell loc P c C s) {i : I}
    (hi : i ∈ block P c v s n r j) :
    loc i ∈ region (node c v s n j) r ∧ tube loc c A α s i ∧ i ∈ C := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  have h₀ : r ≤ B*r := Nat.le_mul_of_pos_left _ (show 0 < B by have := h.width; omega)
  obtain ⟨hx',ht⟩ := lifted h hv hA he hj hc (region_mono _ h₀ hx)
  exact ⟨hx'.symm ▸ hx,ht⟩

omit [Fintype I] in
theorem volume (h : Room α K s k B n r) (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ 1)
    (he : A v = 0) (hj : j ≤ n) (hc : Cell loc P c C s) :
    (block P c v s n r j).card = (box r).card := by
  have h₀ : r ≤ B*r := Nat.le_mul_of_pos_left _ (show 0 < B by have := h.width; omega)
  have h₁ {x : Site} (hx : x ∈ region (node c v s n j) r) : loc (P x) = x :=
    (lifted h hv hA he hj hc (region_mono _ h₀ hx)).1
  rw [block,Finset.card_image_of_injOn,region,Finset.card_image_of_injective]
  · exact add_right_injective _
  exact fun _ hx _ hy hy' => (h₁ hx).symm.trans ((congrArg loc hy').trans (h₁ hy))

def ratio (n : ℕ) := 27 * (2*(n:ℝ))^3

theorem ratio_pos (hn : 1 ≤ n) : 0 < ratio n := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold ratio
  positivity

omit [Fintype I] [DecidableEq I] in
theorem volume_le (h : Room α K s k B n r) (hc : Cell loc P c C s) :
    (C.card:ℝ) ≤ ratio n * (box r).card := by
  have h₀ : (r:ℝ)^3 ≤ (box r).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show r ≤ 2*r+1 by omega) 3
  refine hc.volume.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h.steps 3) (by norm_num)).trans ?_)
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)

omit [Fintype I] in
theorem pair_sub (h : Room α K s k B n r) (hv : ‖v‖ = 1) (c : Space) (j : ℕ) :
    block P c v s n r j ∪ block P c v s n r (j+1) ⊆
      (region (node c v s n j) (2*r)).image P := by
  refine Finset.union_subset (Finset.image_mono P (region_mono _ (by omega))) (Finset.image_mono P ?_)
  have h₀ := step hv (Nat.cast_nonneg _) h.count h.size h.steps c j
  intro x hx
  rw [mem_region,mem_box_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (node c v s n (j+1)) _).trans ?_
  exact (add_le_add (mem_box_norm.mp (mem_region.mp hx)) (mem_box_norm.mp (mem_region.mp h₀))).trans
    (by exact_mod_cast (show r+r ≤ 2*r by omega))

theorem retain (h : Room α K s k B n r) (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ 1)
    (he : A v = 0) (hc : Cell loc P c C s) (hm : 0 < m) (hU : 0 < U)
    (hb : Bounds g q P c C s B r m U)
    (i : I) (u : I → ℝ) (hu : Entered g q (tube loc c A α s) i u)
    (j : ℕ) (hj : j < n) :
    Lower g u (block P c v s n r j ∪ block P c v s n r (j+1))
      (m^2 / (16 * (U * ratio n)^2)) := by
  let z := node c v s n j
  let D := block P c v s n r j ∪ block P c v s n r (j+1)
  have h₀ := Nat.mul_le_mul_right r h.width
  have h₁ (x : Site) (hx : x ∈ region z (B*r)) :
      ‖point x-c‖ ≤ (s:ℝ)/4 ∧ u (P x) = 1 := by
    obtain ⟨_,ht,hmem⟩ := lifted h hv hA he hj.le hc hx
    exact ⟨(h.inside hA he hv hj.le hx).1, (hu.intact _ ht).trans (hb.clock _ hmem)⟩
  have h₂ : D ⊆ (region z (2*r)).image P := pair_sub h hv c j
  have h₃ : D ⊆ C := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (h₂ hx)
    exact (lifted h hv hA he hj.le hc (region_mono z h₀ hw)).2.2
  have h₄ : (C.card:ℝ) ≤ ratio n * D.card := by
    refine (volume_le h hc).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ?_) (ratio_pos h.count).le)
    rw [← volume h hv hA he hj.le hc]
    exact Finset.card_le_card Finset.subset_union_left
  refine lower g hm (mul_pos hU (ratio_pos h.count)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (h₂ hx)
    exact (h₁ _ (region_mono z h₀ hw)).2
  · intro x hx y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (h₂ hx)
    obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp (h₂ hy)
    exact hb.short z u hu.nonnegative hu.decrease h₁ _ hw _ hw'
  intro x hx
  have h₅ : total g u x D ≤ total g q x C := by
    refine (Finset.sum_le_sum (s := D) (fun y _ => response_mono g hu.decrease x y)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg h₃ (fun _ _ _ => response_nonneg ..)
  refine (h₅.trans (hb.upper _ (h₃ hx))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ hU.le

def fraction (m U : ℝ) (n : ℕ) :=
  gain (m^2 / (16 * U^2)) (m^2 / (16 * (U * ratio n)^2)) (ratio n) n

theorem fraction_pos (hm : 0 < m) (hU : 0 < U) (hn : 1 ≤ n) : 0 < fraction m U n := by
  have hr := ratio_pos hn
  exact gain_pos (by positivity) (by positivity) hr _

theorem fraction_scale (m U : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    fraction (m*a) (U*a) n = fraction m U n := by
  unfold fraction
  congr 1
  · field_simp
  rw [mul_right_comm U a, mul_pow, mul_pow,← mul_assoc]
  exact mul_div_mul_right _ _ (sq_pos_of_pos ha).ne'

theorem successful_all (g : NonGaussian.Bridge.Graph I E)
    (T : ℕ → Finset I) (D G : I → I → Prop) (V : I → Prop)
    (hq : 0 ≤ q) (a : I) {d e L : ℝ}
    (hd : 0 < d) (he : 0 < e) (hL : 0 < L)
    (hh : Lower g q C d) (hC : ∀ j ≤ n, (C.card:ℝ) ≤ L * (T j).card)
    (ht : ∀ j ≤ n, T j ⊆ C) (hu : ∀ i ∈ T 0, V i)
    (hc : ∀ i < n, (T i).card ≤ (T (i+1)).card)
    (hl : ∀ j u, Entered g q V j u → ∀ i < n, Lower g u (T i ∪ T (i+1)) e)
    (hg : ∀ j, V j → (∀ b ∈ T 0, Gate D G V j b) ∨ (∀ b ∈ T n, Gate D G V j b)) :
    ENNReal.ofReal (gain d e L n * total g q a C) ≤ row g q a C (event D G) := by
  by_cases ha : V a
  · obtain ⟨j,hj,h⟩ : ∃ j ≤ n, ∀ b ∈ T j, Gate D G V a b := by
      rcases hg a ha with h|h
      · exact ⟨0,Nat.zero_le _,h⟩
      exact ⟨n,le_rfl,h⟩
    have h₀ := Lower.pay (a := a) g hh (Finset.Subset.refl _) (ht j hj) hd.le hL (hC j hj)
    have h₁ : 0 ≤ d/L * total g q a C :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => response_nonneg ..)
    rw [gain,mul_assoc]
    refine (ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_left h₁ (min_le_left ..)).trans h₀)).trans ?_
    refine (first_lower D G V g hq a (ht j hj) h).trans ?_
    rw [row,row]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [NonGaussian.Bridge.tested_cons,NonGaussian.Bridge.tested_cons]
    refine tsum_le_tsum fun w => mul_le_mul_of_nonneg_right ?_ zero_le
    rw [first]
    split
    · rename_i hs
      have hw : Early D G b (a::w) := ⟨[],a,w,rfl,by simp,hs.2⟩
      rw [event,ite_eq_left hw]
    exact zero_le
  exact successful g T D G V hq ha hd he hL hh (hC 0 (Nat.zero_le _)) ht hu hc hl hg

theorem displacement (h : Room α K s k B n r) (hA : ‖A‖ ≤ 1)
    (hc : Cell loc P c C s) (hm : 0 < m) (hU : 0 < U)
    (hb : Bounds g q P c C s B r m U) (hq : 0 ≤ q) (a : I) :
    ENNReal.ofReal (fraction m U n * total g q a C) ≤
      row g q a C (event (child loc K k) (good loc C A α s k)) := by
  obtain ⟨v,hv,he⟩ := perpendicular A
  let V := tube loc c A α s
  let T := block P c v s n r
  have h₀ : ∀ i, V i → i ∈ C := fun i hi => hc.inside i hi.1
  have hr := ratio_pos h.count
  have h₁ (j) (hj : j ≤ n) : (T j).card = (box r).card := volume h hv hA he hj hc
  refine successful_all g T _ _ V hq a
    (by positivity : 0 < m^2 / (16 * U^2)) (by positivity) hr
    (lower g hm hU hb.clock hb.lower hb.upper) ?_ ?_ ?_ ?_
    (retain h hv hA he hc hm hU hb) ?_
  · intro j hj
    rw [h₁ _ hj]
    exact volume_le h hc
  · exact fun j hj _ hi => (members h hv hA he hj hc hi).2.2
  · exact fun _ hi => (members h hv hA he (Nat.zero_le _) hc hi).2.1
  · intro j hj
    rw [h₁ _ hj.le,h₁ _ hj]
  intro i hi
  by_cases hz : (s:ℝ)/8 ≤ ‖point (loc i) - axis c v s n 0‖
  · exact .inl (fun _ hy => Room.gate loc h hA he hv (Nat.zero_le _) h₀ hi
      (members h hv hA he (Nat.zero_le _) hc hy).1 hz)
  have hz' : (s:ℝ)/8 ≤ ‖point (loc i) - axis c v s n n‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (axis c v s n n)
      (point (loc i)) (axis c v s n 0)
    rw [span hv (Nat.cast_nonneg _) h.count,norm_sub_rev (axis c v s n n)] at hh
    linarith only [hh,lt_of_not_ge hz]
  exact .inr (fun _ hy => Room.gate loc h hA he hv le_rfl h₀ hi
    (members h hv hA he le_rfl hc hy).1 hz')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
