module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Result

/-! Averaged ordinary labels on a positive part of the inner sites and one double label at an
inner site, for the outer windows of a still interval, replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (Window unit unit_nonneg arm)
open Combine (IsShell Still windowed_slide)
open Tensor (point)
open Threshold (BoundaryState)
open Ratio.Trace (slide slide_apply)
open Decay.Graph.State (mass two)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {S : Finset Site} {a b C : ℝ}

theorem heap_apply (S : Finset Site) (x : Site) :
    heap S x = open Classical in if x ∈ S then 1 else 0 := by
  classical
  simp [heap, unit, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The response of the averaged label. -/
theorem two_heap (W : Window) (S : Finset Site) :
    two i j ν (heap S) W = ∑ y ∈ S, two i j ν (unit y) W := by
  have he (f : Window) : two i j ν f W = massMap i j ν W 0 f := by
    rw [massMap_apply]
    simp [two, mass]
  rw [he, heap, map_sum]
  exact sum_congr rfl fun y _ => (he _).symm

/-- Averaged labels are free if their response is one and their defect is small. -/
theorem heap_free (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) {e : ℝ} (he : 0 ≤ e) (A : ℕ)
    (hr : ∀ y ∈ S, 1 - e ≤ two i j ν (unit y) W)
    (hd : A * Decay.Graph.State.deficit i j ν W (heap S) (heap S) ≤ (e * S.card) ^ 2)
    (Q : Multiset Window) (hQ : ∀ g ∈ Q, 0 ≤ g) (hA : Q.card ≤ A) :
    (1 - 2 * e) * S.card * mass i j ν W Q ≤ mass i j ν W (heap S ::ₘ Q) := by
  have hm := mass_nonneg h hij hW hQ
  rcases hm.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨heap_nonneg S, hQ⟩)
  have h1 := (Decay.Graph.State.mass_error h hij hW (heap_nonneg S) hQ h0).2
  have hD := Decay.Graph.State.deficit_nonneg h hij W (heap_nonneg S) (heap_nonneg S)
  have h2 : √(Q.card * Decay.Graph.State.deficit i j ν W (heap S) (heap S)) ≤ e * S.card :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hA) hD).trans hd⟩
  have h3 : (1 - e) * S.card ≤ two i j ν (heap S) W := by
    rw [two_heap, mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hr
  have h4 := (abs_le.mp (h1.trans h2)).1
  rw [← le_div_iff₀ h0]
  linarith

/-- The defect of the averaged label over any set of inner sites. -/
theorem heap_defect (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (b C : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, Still i j ν κ m n →
      ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ S ⊆ box (⌈b⌉₊ * 2 ^ m),
        Decay.Graph.State.deficit i j ν w (heap S) (heap S) ≤ τ * (((2 ^ m : ℕ) : ℝ) ^ 3) ^ 2 := by
  let B := ⌈b⌉₊ + 1
  let Γ : ℝ := (3 * (B : ℝ)) ^ 3
  have hΓ : 0 < Γ := by positivity
  obtain ⟨κ, hκ, M, m₀, hQ⟩ := Far.quiet hN h hij hq a b C ha B (τ / Γ ^ 2) (by positivity)
  refine ⟨κ, hκ, M, m₀, fun m hm n hn hs w hw S hS => ?_⟩
  have hsup : (heap S).support ⊆ box (⌈b⌉₊ * 2 ^ m) := fun x hx => by
    rw [Finsupp.mem_support_iff, heap_apply] at hx
    exact hS (by_contra fun hn => hx (ite_eq_right hn))
  have hle (x : Site) : heap S x ≤ 1 := by
    rw [heap_apply]
    split_ifs
    exacts [le_rfl, zero_le_one]
  have hd := Far.defect_bounded h hij hw.nonneg (heap_nonneg S) (r := 2 ^ m / 1000) (A := B * 2 ^ m)
    (L := ⌈b⌉₊ * 2 ^ m) (by
      have := Nat.div_le_self (2 ^ m) 1000
      simp only [B, add_mul, one_mul]
      omega) hsup zero_le_one (by positivity : 0 ≤ τ / Γ ^ 2) hle (hQ m hm n hn hs w hw)
  have h1 : (2 * ((B * 2 ^ m : ℕ) : ℝ) + 1) ^ 3 ≤ Γ * ((2 ^ m : ℕ) : ℝ) ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h2 : (1 : ℝ) ≤ ((B * 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (by positivity : 0 < 2 ^ m)
    push_cast at h2 ⊢
    linarith
  rw [Far.defect_swap] at hd
  refine (hd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h1 zero_le_one) 2) (by positivity))).trans_eq ?_
  field_simp

/-- An outer window seen from an inner site, with its response normalized. -/
theorem shell_slide (h : BoundaryState β ν) {n : ℕ} (hw : IsShell i j ν a b C (2 ^ n) W)
    {y : Site}
    (hy : ‖point (2 ^ n) y‖ ≤ min (a / 2) b) (hr : 1 / 2 ≤ two i j ν (unit y) W) :
    IsShell i j ν (a / 2) (2 * b) (2 * C) (2 ^ n) ((two i j ν (unit y) W)⁻¹ • slide (-y) W) := by
  set V := two i j ν (unit y) W
  have hV : 0 < V := by linarith
  have hu : unit y = slide y (unit 0) := by
    ext x
    rw [slide_apply]
    simp only [unit, Finsupp.single_apply]
    exact if_congr (by rw [eq_comm (a := (0 : Site)), sub_eq_zero, eq_comm]) rfl rfl
  have hW : W = slide y (slide (-y) W) := by
    ext x
    rw [slide_apply, slide_apply]
    congr 1
    abel
  let w := V⁻¹ • slide (-y) W
  have hx (x : Site) : w x = V⁻¹ * W (x + y) := by
    simp only [w, Finsupp.smul_apply, slide_apply, smul_eq_mul, sub_neg_eq_add]
  have hVi : V⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV two_pos]
    linarith
  have htwo : Duration.two i j ν (unit 0) (slide (-y) W) = V := by
    have h1 := windowed_slide (i := i) (j := j) h.stationary y {unit 0} {slide (-y) W}
    simp only [Multiset.map_singleton, ← hu, ← hW] at h1
    exact h1.symm
  change IsShell i j ν (a / 2) (2 * b) (2 * C) (2 ^ n) w
  exact {
    nonneg := fun x => by
      rw [hx]
      exact mul_nonneg (inv_nonneg.mpr hV.le) (hw.nonneg _)
    support := fun x h0 => by
      rw [hx] at h0
      obtain ⟨h1, h2⟩ := hw.support _ (right_ne_zero_of_mul h0)
      have h3 := norm_sub_le (point (2 ^ n) (x + y)) (point (2 ^ n) y)
      have h4 := Combine.norm_point_add (R := 2 ^ n) x y
      rw [← Far.point_sub, add_sub_cancel_right] at h3
      have h5 := hy.trans (min_le_left _ _)
      have h6 := hy.trans (min_le_right _ _)
      constructor <;> linarith
    unit := by
      have h1 : Duration.two i j ν (unit 0) w = V⁻¹ * Duration.two i j ν (unit 0) (slide (-y) W) := by
        change Duration.slot i j ν {unit 0} 0 w = _ * Duration.slot i j ν {unit 0} 0 (slide (-y) W)
        rw [map_smul, smul_eq_mul]
      rw [h1, htwo, inv_mul_cancel₀ hV.ne']
    height := fun x => by
      rw [hx]
      have h1 := hw.height (x + y)
      refine (mul_le_mul hVi h1 (hw.nonneg _) two_pos.le).trans_eq ?_
      ring }

/-- One double label at an inner site is the second arm mass of a shifted window. -/
theorem pole_lower (h : BoundaryState β ν) {n : ℕ} (hw : IsShell i j ν a b C (2 ^ n) W)
    {y : Site}
    (hy : ‖point (2 ^ n) y‖ ≤ min (a / 2) b) (hr : 1 / 2 ≤ two i j ν (unit y) W) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ w, IsShell i j ν (a / 2) (2 * b) (2 * C) (2 ^ n) w → q ≤ arm i j ν w 2) :
    q / 4 ≤ pole i j ν W y := by
  set V := two i j ν (unit y) W
  have hV : 0 < V := by linarith
  have hu : unit y = slide y (unit 0) := by
    ext x
    rw [slide_apply]
    simp only [unit, Finsupp.single_apply]
    exact if_congr (by rw [eq_comm (a := (0 : Site)), sub_eq_zero, eq_comm]) rfl rfl
  have hW : W = slide y (slide (-y) W) := by
    ext x
    rw [slide_apply, slide_apply]
    congr 1
    abel
  let w := V⁻¹ • slide (-y) W
  have hx (x : Site) : w x = V⁻¹ * W (x + y) := by
    simp only [w, Finsupp.smul_apply, slide_apply, smul_eq_mul, sub_neg_eq_add]
  have hVi : V⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV two_pos]
    linarith
  have htwo : Duration.two i j ν (unit 0) (slide (-y) W) = V := by
    have h1 := windowed_slide (i := i) (j := j) h.stationary y {unit 0} {slide (-y) W}
    simp only [Multiset.map_singleton, ← hu, ← hW] at h1
    exact h1.symm
  have hshell : IsShell i j ν (a / 2) (2 * b) (2 * C) (2 ^ n) w := shell_slide h hw hy hr
  have h1 := hs w hshell
  have h2 : arm i j ν w 2 = (V⁻¹) ^ 2 * pole i j ν W y := by
    have h3 := Duration.windowed_smul (i := i) (j := j) (ν := ν) (Multiset.replicate 2 (unit 0)) 0 V⁻¹
      (Multiset.replicate 2 (slide (-y) W))
    simp only [Multiset.map_replicate, add_zero, Multiset.card_replicate] at h3
    have h4 := windowed_slide (i := i) (j := j) h.stationary y (Multiset.replicate 2 (unit 0))
      (Multiset.replicate 2 (slide (-y) W))
    simp only [Multiset.map_replicate, ← hu, ← hW] at h4
    rw [arm, Duration.row, Multiset.replicate_zero, zero_add, h3, ← h4, pole, mass]
    simp [Multiset.replicate_succ, mul_div_assoc]
  rw [h2] at h1
  have h3 : 0 ≤ pole i j ν W y := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (by positivity : 0 < V⁻¹ ^ 2) (not_le.mp hn)
    linarith
  have h4 : V⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ (inv_nonneg.mpr hV.le) hVi 2).trans_eq (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h4 h3]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
