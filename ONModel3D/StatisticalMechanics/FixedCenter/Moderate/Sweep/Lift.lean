module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Table
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! A continuous section from tables of outer coordinates to spins, moderate.md,
section 四. Every reading which depends only on the outer coordinates becomes a function of
the table. The conditional means over the angles in the plane replace the coordinate along
the field and the difference of two products against bounded measurable outer factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Plane (radius place Visible magnet split bracket energy coupling charge)

section Section

variable {I : Type} {N : ℕ+} {a b : Fin N}

/-- The coordinates outside the plane of `a` and `b`. -/
def outer (a b : Fin N) (σ : I → Spin N) : Table I (Residual a b) :=
  fun κ => (σ κ.1).val κ.2.val

/-- The radial contraction of a row to the closed unit ball. -/
def ball (r : Residual a b → ℝ) : Disc a b :=
  ⟨(max 1 ‖WithLp.toLp 2 r‖)⁻¹ • WithLp.toLp 2 r, by
    have h : 0 ≤ max 1 ‖WithLp.toLp 2 r‖ := zero_le_one.trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) h⟩

/-- A spin configuration with the given outer coordinates and the angle zero. -/
def lift (hab : a ≠ b) (z : Table I (Residual a b)) (i : I) : Spin N :=
  joinSpin hab (ball fun k => z (i, k), 1)

theorem norm_row (r : Residual a b → ℝ) : ‖WithLp.toLp 2 r‖ ^ 2 = ∑ k, r k ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem ball_val {r : Residual a b → ℝ} (h : ∑ k, r k ^ 2 ≤ 1) :
    (ball r).val = WithLp.toLp 2 r := by
  rw [← norm_row] at h
  have h1 : ‖WithLp.toLp 2 r‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mp h
  simp only [ball, max_eq_left h1, inv_one, one_smul]

theorem ball_spinProj (s : Spin N) :
    ball (fun k : Residual a b => s.val k.val) = spinProj a b s := by
  refine Subtype.ext (ball_val ?_)
  rw [← norm_row]
  exact pow_le_one₀ (norm_nonneg _) (disc_norm_le (spinProj a b s))

theorem continuous_ball : Continuous (ball (a := a) (b := b)) := by
  have h : Continuous fun r : Residual a b → ℝ => (WithLp.toLp 2 r : Transverse a b) :=
    PiLp.continuous_toLp 2 _
  exact ((((continuous_const.max h.norm).inv₀ fun r =>
    (zero_lt_one.trans_le (le_max_left 1 _)).ne').smul h)).subtype_mk _

theorem discRadius_ball_pos {r : Residual a b → ℝ} (h : ∑ k, r k ^ 2 < 1) :
    0 < discRadius (ball r) := by
  refine discRadius_pos ?_
  rw [ball_val h.le]
  rw [← norm_row] at h
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp h

theorem discRadius_ball_zero {r : Residual a b → ℝ} (h : 1 ≤ ∑ k, r k ^ 2) :
    discRadius (ball r) = 0 := by
  rw [← norm_row] at h
  have h1 : 1 ≤ ‖WithLp.toLp 2 r‖ := (one_le_sq_iff₀ (norm_nonneg _)).mp h
  have h2 : ‖(ball r).val‖ = 1 := by
    simp only [ball, max_eq_right h1]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (zero_lt_one.trans_le h1).ne'
  rw [discRadius, h2]
  simp

variable (hab : a ≠ b)

theorem spinProj_lift (z : Table I (Residual a b)) (i : I) :
    spinProj a b (lift hab z i) = ball fun k => z (i, k) := spinProj_joinSpin _ _ _

theorem radius_lift (z : Table I (Residual a b)) (i : I) :
    radius a b (lift hab z i) = discRadius (ball fun k => z (i, k)) := by
  rw [radius, spinProj_lift]

theorem spinProj_lift_outer (σ : I → Spin N) (i : I) :
    spinProj a b (lift hab (outer a b σ) i) = spinProj a b (σ i) := by
  rw [spinProj_lift]
  exact ball_spinProj (σ i)

theorem outer_lift {z : Table I (Residual a b)} (h : ∀ i, ∑ k, z (i, k) ^ 2 ≤ 1) :
    outer a b (lift hab z) = z := by
  funext κ
  exact (joinSpin_other hab _ _ κ.2.val κ.2.property.1 κ.2.property.2).trans
    (congrFun (congrArg WithLp.ofLp (ball_val (h κ.1))) κ.2)

theorem continuous_lift : Continuous (lift (I := I) hab) :=
  continuous_pi fun i => (continuous_joinSpin hab).comp ((continuous_ball.comp
    (continuous_pi fun k => continuous_apply (i, k))).prodMk continuous_const)

theorem continuous_outer (a b : Fin N) : Continuous (outer (I := I) a b) :=
  continuous_pi fun κ => (EuclideanSpace.proj κ.2.val).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply κ.1))

theorem cube_outer (σ : I → Spin N) : Cube (outer a b σ) := fun κ =>
  (PiLp.norm_apply_le (σ κ.1).val κ.2.val).trans_eq (norm_eq_of_mem_sphere (σ κ.1))

theorem lift_congr {z z' : Table I (Residual a b)} {i : I} (h : ∀ k, z (i, k) = z' (i, k)) :
    lift hab z i = lift hab z' i := by
  simp only [lift, h]

theorem known_lift {S : Finset I} {G : (I → Spin N) → ℝ} (hG : Record.Known a b S G)
    (σ : I → Spin N) : G (lift hab (outer a b σ)) = G σ :=
  hG σ _ fun i _ => (spinProj_lift_outer hab σ i).symm

theorem reads_lift {S : Finset I} {G : (I → Spin N) → ℝ} (hG : Record.Known a b S G) :
    ∀ z z' : Table I (Residual a b), (∀ i ∈ S, ∀ k, z (i, k) = z' (i, k)) →
      G (lift hab z) = G (lift hab z') := fun _ _ h =>
  hG _ _ fun i hi => congrArg _ (lift_congr hab fun k => (h i hi k).symm)

variable {hab} in
theorem visible_known [Fintype I] {G : (I → Spin N) → ℝ} (hG : Visible hab G) :
    Record.Known a b Finset.univ G := fun σ τ h => by
  rw [← hG σ 1, ← hG τ 1]
  refine congrArg G (funext fun i => ?_)
  rw [place, place, h i (Finset.mem_univ i)]

theorem known_outer [Fintype I] (g : Table I (Residual a b) → ℝ) :
    Record.Known a b Finset.univ fun σ => g (outer a b σ) := fun σ τ h => by
  refine congrArg g (funext fun κ => ?_)
  exact congrArg (fun u : Disc a b => u.val κ.2) (h κ.1 (Finset.mem_univ _)).symm

variable {hab} in
/-- A reading which depends only on the outer coordinates passes through the table. -/
theorem visible_lift [Fintype I] {G : (I → Spin N) → ℝ} (hG : Visible hab G) (σ : I → Spin N) :
    G (lift hab (outer a b σ)) = G σ := known_lift hab (visible_known hG) σ

end Section

section Reading

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

theorem continuous_magnet (i : I) : Continuous fun σ => magnet a b u v J h σ i :=
  ((Large.Plane.continuous_radius a b).comp (continuous_apply i)).mul
    (Large.Plane.continuous_bracket (F := fun _ x => XY.re (x i))
      ((Large.Plane.continuous_re i).comp continuous_snd))

theorem continuous_split (i j : I) : Continuous fun σ => split a b u v J h σ i j :=
  (((Large.Plane.continuous_radius a b).comp (continuous_apply i)).mul
    ((Large.Plane.continuous_radius a b).comp (continuous_apply j))).mul
    (Large.Plane.continuous_bracket (F := fun _ x => XY.re (x i * x j))
      ((Large.Plane.continuous_re_mul i j).comp continuous_snd))

theorem visible_magnet (hab : a ≠ b) (i : I) :
    Visible hab fun σ => magnet a b u v J h σ i := fun σ x => by
  simp only [magnet, Large.Plane.radius_place, Large.Plane.bracket_place]

theorem visible_split (hab : a ≠ b) (i j : I) :
    Visible hab fun σ => split a b u v J h σ i j := fun σ x => by
  simp only [split, Large.Plane.radius_place, Large.Plane.bracket_place]

theorem abs_re_le (z : Circle) : |XY.re z| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)

theorem magnet_le_one (σ : I → Spin N) (i : I) : magnet a b u v J h σ i ≤ 1 := by
  have h1 := Large.Plane.abs_bracket_le (a := a) (b := b) (u := u) (v := v) (J := J) (h := h)
    (σ := σ) (Large.Plane.continuous_re i) fun x => abs_re_le (x i)
  exact (mul_le_of_le_one_right (Large.Plane.radius_nonneg _) ((le_abs_self _).trans h1)).trans
    (Large.Plane.radius_le_one _)

theorem split_le_one (σ : I → Spin N) (i j : I) : split a b u v J h σ i j ≤ 1 := by
  have h1 := Large.Plane.abs_bracket_le (a := a) (b := b) (u := u) (v := v) (J := J) (h := h)
    (σ := σ) (Large.Plane.continuous_re_mul i j) fun x => abs_re_le (x i * x j)
  exact (mul_le_of_le_one_right (mul_nonneg (Large.Plane.radius_nonneg _)
    (Large.Plane.radius_nonneg _)) ((le_abs_self _).trans h1)).trans
      ((mul_le_of_le_one_right (Large.Plane.radius_nonneg _)
        (Large.Plane.radius_le_one _)).trans (Large.Plane.radius_le_one _))

variable [DecidableEq I]

/-- The conditional mean given all outer coordinates is the average over the angles. -/
theorem look_univ (hU : Visible hab U) (F : (I → Spin N) → ℝ) (σ : I → Spin N) :
    look hab (energy a u v J h U) F Finset.univ σ =
      bracket a b u v J h σ fun x => F (place hab σ x) := by
  have hg (η : I → Spin N) (x : I → Circle) : graft hab Finset.univ σ η x = place hab σ x := by
    funext i
    simp only [graft, Finset.mem_univ, ite_true, place]
  have hs (f : (I → Circle) → ℝ) :
      ∫ q : (I → Spin N) × (I → Circle), f q.2 ∂(prior I N).prod (XY.product I) =
        ∫ x, f x ∂XY.product I := by
    rw [integral_fun_snd, probReal_univ, one_smul]
  simp only [look, hg]
  rw [hs fun x => F (place hab σ x) * Real.exp (energy a u v J h U (place hab σ x)),
    hs fun x => Real.exp (energy a u v J h U (place hab σ x))]
  simp only [Large.Plane.exp_energy_place hab hU, mul_left_comm (F _), integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

variable {g : Table I (Residual a b) → ℝ}

/-- An outer factor passes through the average over the angles. -/
theorem mean_tame_bracket (hU : Visible hab U) (hc : Continuous U) (hg : Tame g)
    {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    mean (energy a u v J h U) (fun σ => g (outer a b σ) *
        bracket a b u v J h σ fun x => F (place hab σ x)) =
      mean (energy a u v J h U) fun σ => g (outer a b σ) * F σ := by
  obtain ⟨K, hK⟩ := hg.bounded
  simp only [← look_univ hU]
  exact Record.mean_known_look hab (Large.Plane.continuous_energy hc) hF (known_outer g)
    (hg.measurable.comp (continuous_outer a b).measurable) fun σ => hK _ (cube_outer σ)

theorem mean_magnet (hU : Visible hab U) (hc : Continuous U) (hg : Tame g) (i : I) :
    mean (energy a u v J h U) (fun σ => g (outer a b σ) * magnet a b u v J h σ i) =
      mean (energy a u v J h U) fun σ => g (outer a b σ) * (σ i).val a := by
  have hp : Continuous fun σ : I → Spin N => (σ i).val a :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  refine Eq.trans ?_ (mean_tame_bracket hU hc hg hp)
  refine congrArg (mean _) (funext fun σ => congrArg _ ?_)
  rw [magnet, ← Large.Plane.bracket_const_mul]
  exact congrArg _ (funext fun x => (Large.Plane.place_first hab σ x i).symm)

theorem mean_split (hU : Visible hab U) (hc : Continuous U) (hg : Tame g) (i j : I) :
    mean (energy a u v J h U) (fun σ => g (outer a b σ) * split a b u v J h σ i j) =
      mean (energy a u v J h U) fun σ => g (outer a b σ) *
        ((σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b) := by
  have hp (i : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ i).val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
  refine Eq.trans ?_ (mean_tame_bracket hU hc hg
    (((hp i a).mul (hp j a)).sub ((hp i b).mul (hp j b))))
  refine congrArg (mean _) (funext fun σ => congrArg _ ?_)
  rw [split, ← Large.Plane.bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  simp only [Large.Plane.place_first, Large.Plane.place_second, XY.real_mul]
  ring

end Reading

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
