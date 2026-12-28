module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Order.Interval.Set.Infinite

/-! Move a finite magnetic configuration toward negative time along
an analytic affine path. Only finitely many slopes in a coordinate
plane can hit a prescribed point. Two conserved linear coordinates
give a uniform positive separation for the entire line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {m : ℕ} {y : Config 2 m}

def drift (v : Point 2) (y : Config 2 m) (s : ℝ) : Config 2 m :=
  fun i => y i + s • v

theorem drift_injective (v : Point 2) (hy : Function.Injective y) (t : ℝ) :
    Function.Injective (drift v y t) :=
  fun _ _ he => hy (add_right_cancel he)

theorem drift_analytic (v : Point 2) (y : Config 2 m) (s : ℝ) :
    AnalyticAt ℝ (drift v y) s := by
  change AnalyticAt ℝ (fun t : ℝ => y + t • (fun _ : Fin m => v)) s
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem drift_far {v : Point 2} (hv : v 0 < 0) (y : Config 2 m) (ρ : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ j, drift v y t j 0 < ρ := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop ((y j 0 - ρ) / (-v 0))] with t ht
  have h := (div_lt_iff₀ (neg_pos.mpr hv)).mp ht
  change y j 0 + t * v 0 < ρ
  linarith

private def transverse (a : ℝ) (x : Point 2) : ℝ :=
  |x 1 + a * x 0| + |x 2|

private theorem transverse_pos {a : ℝ} {x : Point 2}
    (hx : x ≠ 0) (ha : a ≠ -x 1 / x 0) : 0 < transverse a x := by
  by_cases he : x 1 + a * x 0 = 0
  · have h₀ : x 0 = 0 := by
      by_contra hn
      exact ha ((eq_div_iff hn).mpr (by linarith))
    have h₁ : x 1 = 0 := by simpa only [h₀, mul_zero, add_zero] using he
    have h₂ : x 2 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h₂)
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr he) (abs_nonneg _)

private theorem transverse_le {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (x : Point 2) :
    transverse a x ≤ 3 * radius x := by
  have he (k : Fin 3) : |x k| ≤ radius x :=
    (Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm x k).trans (Scaling.Collision.norm_le_radius x))
  have h : |a * x 0| ≤ |x 0| := by
    rw [abs_mul, abs_of_pos ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2.le
  unfold transverse
  linarith [abs_add_le (x 1) (a*x 0), he 0, he 1, he 2]

private theorem transverse_line (a t : ℝ) (x : Point 2) :
    transverse a (x + t • ![-1,a,0]) = transverse a x := by
  have he : (x + t • ![-1,a,0]) 1 + a * (x + t • ![-1,a,0]) 0 = x 1 + a * x 0 := by
    change x 1 + t * a + a * (x 0 + t * -1) = _
    ring
  have hf : (x + t • ![-1,a,0]) 2 = x 2 := by
    change x 2 + t * 0 = _
    ring
  rw [transverse, transverse, he, hf]

/-- The direction can have unit Euclidean length and a strictly
negative first coordinate, with an arbitrarily small positive slope. -/
theorem exists_unit_drift (p : Point 2) {y : Config 2 m} (hy : ∀ j, y j ≠ p)
    {η : ℝ} (hη : 0 < η) :
    ∃ (v : Point 2) (r : ℝ), radius v = 1 ∧ v 0 < 0 ∧ v 2 = 0 ∧
      0 < v 1 ∧ v 1 < η * (-v 0) ∧ 0 < r ∧
      ∀ t : ℝ, ∀ j, r < radius (drift v y t j - p) := by
  let s := fun j : Fin m => -((y j - p) 1) / ((y j - p) 0)
  obtain ⟨a,ha,hs⟩ := (Set.Ioo_infinite (lt_min hη zero_lt_one)).exists_notMem_finite
    (Set.finite_range s)
  have hpos (j : Fin m) : 0 < transverse a (y j - p) :=
    transverse_pos (sub_ne_zero.mpr (hy j)) (fun he => hs ⟨j, he.symm⟩)
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, r < transverse a (y j - p) / 3 :=
    eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (div_pos (hpos j) (by norm_num)))
  obtain ⟨r,hr,hr'⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and ht).exists
  let u : Point 2 := ![-1,a,0]
  have hu : 0 < radius u := Geometry.radius_pos (by
    intro he
    have ht : (-1:ℝ) = 0 := congrFun he 0
    norm_num at ht)
  let v := (radius u)⁻¹ • u
  refine ⟨v,r,?_,?_,?_,?_,?_,hr,?_⟩
  · unfold v
    rw [Geometry.radius_smul (inv_pos.mpr hu).le, inv_mul_cancel₀ hu.ne']
  · change (radius u)⁻¹ * (-1) < 0
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hu) neg_one_lt_zero
  · change (radius u)⁻¹ * 0 = 0
    exact mul_zero _
  · change 0 < (radius u)⁻¹ * a
    exact mul_pos (inv_pos.mpr hu) ha.1
  · change (radius u)⁻¹ * a < η * (-((radius u)⁻¹ * (-1)))
    rw [mul_neg_one, neg_neg, mul_comm η]
    exact mul_lt_mul_of_pos_left (lt_min_iff.mp ha.2).1 (inv_pos.mpr hu)
  · intro t j
    have he : drift v y t j - p = (y j-p)+(t*(radius u)⁻¹) • u := by
      change y j + t • ((radius u)⁻¹ • u) - p = _
      rw [smul_smul]
      abel
    have h := transverse_le (a:=a) ⟨ha.1, (lt_min_iff.mp ha.2).2⟩ (drift v y t j-p)
    have hw : transverse a (drift v y t j - p) = transverse a (y j-p) := by
      rw [he]
      exact transverse_line a _ _
    rw [hw] at h
    linarith [hr' j]

theorem exists_drift (p : Point 2) {y : Config 2 m} (hy : ∀ j, y j ≠ p) :
    ∃ (v : Point 2) (r : ℝ), 0 < r ∧
      (∀ t : ℝ, 0 ≤ t → ∀ j, r < radius (drift v y t j - p)) ∧
      (∀ ρ : ℝ, ∀ᶠ t : ℝ in atTop, ∀ j, drift v y t j 0 < ρ) := by
  obtain ⟨v,r,_,hv,_,_,_,hr,hs⟩ := exists_unit_drift p hy zero_lt_one
  exact ⟨v,r,hr,fun t _ => hs t,drift_far hv y⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
