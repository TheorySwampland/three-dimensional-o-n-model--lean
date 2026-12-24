module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Lift

/-! The linear energy of independent sites in a prescribed exterior and its
horizontal derivatives, uniform-phase-diagram/center/smooth.md, lines 53–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity

variable {I : Type*} [DecidableEq I] {N : ℕ+} {i j a : Fin N} {t : I} {k : I → Fin N → ℝ}

/-- The part of the exterior field outside the plane, read by the spin. -/
def outer (i j : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  ∑ c ∈ outside i j, k t c * (σ t).val c

def slope (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  radius i j t σ * k t a - (σ t).val a * outer i j k t σ

def bend (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  -2 * (σ t).val a * radius i j t σ * k t a - radius i j t σ * outer i j k t σ +
    (σ t).val a ^ 2 * outer i j k t σ

omit [DecidableEq I] in
theorem continuous_outer (i j : Fin N) (k : I → Fin N → ℝ) (t : I) :
    Continuous (outer i j k t) :=
  continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_coord t c)

omit [DecidableEq I] in
theorem continuous_slope (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) :
    Continuous (slope i j a k t) :=
  ((continuous_radius i j t).mul continuous_const).sub
    ((continuous_coord t a).mul (continuous_outer i j k t))

omit [DecidableEq I] in
theorem continuous_bend (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) :
    Continuous (bend i j a k t) := by
  have hu := continuous_coord (I := I) t a
  have hr := continuous_radius (I := I) i j t
  have ho := continuous_outer i j k t
  unfold bend
  fun_prop

theorem lift_radius (hij : i ≠ j) (ha : a = i ∨ a = j) :
    Lift i j a t (radius i j t) (fun σ => -2 * (σ t).val a * radius i j t σ) := by
  have hi := continuous_coord (I := I) t i
  have hj := continuous_coord (I := I) t j
  rcases ha with rfl | rfl
  · have h1 := (lift_self (t := t) hij (Or.inl rfl)).mul hi hi (lift_self hij (Or.inl rfl))
    have h2 := (lift_plane (i := a) (j := j) (t := t) hij (Or.inr rfl)).mul hj hj
      (lift_plane hij (Or.inr rfl))
    have h := ((Lift.const (1:ℝ)).sub h1).sub h2
    simp only [← sq] at h
    exact h.congr fun σ => by ring
  · have h1 := (lift_plane (i := i) (j := a) (t := t) hij.symm (Or.inl rfl)).mul hi hi
      (lift_plane hij.symm (Or.inl rfl))
    have h2 := (lift_self (t := t) hij (Or.inr rfl)).mul hj hj (lift_self hij (Or.inr rfl))
    have h := ((Lift.const (1:ℝ)).sub h1).sub h2
    simp only [← sq] at h
    exact h.congr fun σ => by ring

theorem lift_outer (ha : a = i ∨ a = j) :
    Lift i j a t (outer i j k t) (fun σ => -((σ t).val a * outer i j k t σ)) := by
  have h := Lift.sum (outside i j) (f := fun c (σ : I → Spin N) => k t c * (σ t).val c)
    (fun c hc => (lift_outside (t := t) hc ha).const_mul (k t c))
  exact h.congr fun σ => by
    simp only [outer, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem lift_slope (hij : i ≠ j) (ha : a = i ∨ a = j) :
    Lift i j a t (slope i j a k t) (bend i j a k t) := by
  have h1 := (lift_radius (t := t) hij ha).const_mul (k t a)
  have h2 := (lift_self (t := t) hij ha).mul (continuous_coord t a) (continuous_outer i j k t)
    (lift_outer (k := k) ha)
  have h := h1.sub h2
  have he : (fun σ : I → Spin N => k t a * radius i j t σ - (σ t).val a * outer i j k t σ) =
      slope i j a k t := by
    funext σ
    unfold slope
    ring
  rw [he] at h
  exact h.congr fun σ => by
    unfold bend
    ring

variable [Fintype I]

def potential (k : I → Fin N → ℝ) (σ : I → Spin N) : ℝ := ∑ s, ∑ c, k s c * (σ s).val c

omit [DecidableEq I] in
theorem continuous_potential (k : I → Fin N → ℝ) : Continuous (potential k) :=
  continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun c _ =>
    continuous_const.mul (continuous_coord s c)

theorem lift_potential (hij : i ≠ j) (ha : a = i ∨ a = j) :
    Lift i j a t (potential k) (slope i j a k t) := by
  let g (c : Fin N) (σ : I → Spin N) : ℝ :=
    if c = a then radius i j t σ else if c ∈ outside i j then -((σ t).val a * (σ t).val c) else 0
  have hc (c : Fin N) : Lift i j a t (fun σ : I → Spin N => (σ t).val c) (g c) := by
    by_cases h : c = a
    · subst c
      exact (lift_self hij ha).congr fun σ => by simp [g]
    · by_cases ho : c ∈ outside i j
      · exact (lift_outside ho ha).congr fun σ => by simp [g, h, ho]
      · have hb : c = i ∨ c = j := by
          rw [mem_outside] at ho
          tauto
        exact (lift_plane (Ne.symm h) hb).congr fun σ => by simp [g, h, ho]
  have hs (s : I) : Lift i j a t (fun σ : I → Spin N => ∑ c, k s c * (σ s).val c)
      (fun σ => if s = t then ∑ c, k t c * g c σ else 0) := by
    by_cases h : s = t
    · subst s
      exact (Lift.sum Finset.univ fun c _ => (hc c).const_mul (k t c)).congr fun σ => by simp
    · exact (Lift.sum Finset.univ fun c _ => (lift_other h c).const_mul (k s c)).congr
        fun σ => by simp [h]
  refine (Lift.sum Finset.univ fun s _ => hs s).congr fun σ => ?_
  rw [Finset.sum_ite_eq' Finset.univ t, ite_eq_left (Finset.mem_univ _)]
  have h := sum_outside hij (fun c => k t c * g c σ)
  have ho : ∑ c ∈ outside i j, k t c * g c σ = -((σ t).val a * outer i j k t σ) := by
    rw [outer, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hca : c ≠ a := by
      rcases ha with rfl | rfl
      exacts [(mem_outside.mp hc).1, (mem_outside.mp hc).2]
    simp only [g, hca, hc, ite_false, ite_true]
    ring
  have hp : k t i * g i σ + k t j * g j σ = radius i j t σ * k t a := by
    have hi : i ∉ outside i j := fun h => (mem_outside.mp h).1 rfl
    have hj : j ∉ outside i j := fun h => (mem_outside.mp h).2 rfl
    rcases ha with rfl | rfl
    · simp only [g, hij.symm, hj, ite_true, ite_false]
      ring
    · simp only [g, hij, hi, ite_true, ite_false]
      ring
  unfold slope
  linarith only [h, ho, hp]

omit [DecidableEq I] [Fintype I] in
theorem outer_sq_le (hij : i ≠ j) {B : ℝ} (hk : ∑ c, k t c ^ 2 ≤ B^2) (σ : I → Spin N) :
    outer i j k t σ ^ 2 ≤ B^2 * radius i j t σ := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq (outside i j) (k t) (fun c => (σ t).val c)).trans ?_
  rw [sum_outside_sq hij]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hk) (radius_nonneg hij t σ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

omit [DecidableEq I] [Fintype I] in
theorem abs_field_le {B : ℝ} (hB : 0 ≤ B) (hk : ∑ c, k t c ^ 2 ≤ B^2) (a : Fin N) :
    |k t a| ≤ B :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun c => k t c ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans hk) hB

omit [DecidableEq I] [Fintype I] in
theorem abs_coord_le (t : I) (a : Fin N) (σ : I → Spin N) : |(σ t).val a| ≤ 1 :=
  (PiLp.norm_apply_le (σ t).val a).trans (norm_eq_of_mem_sphere _).le

omit [DecidableEq I] [Fintype I] in
theorem abs_outer_le (hij : i ≠ j) {B : ℝ} (hB : 0 ≤ B) (hk : ∑ c, k t c ^ 2 ≤ B^2)
    (σ : I → Spin N) : |outer i j k t σ| ≤ B :=
  abs_le_of_sq_le_sq ((outer_sq_le hij hk σ).trans
    (mul_le_of_le_one_right (sq_nonneg _) (radius_le_one t σ))) hB

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
