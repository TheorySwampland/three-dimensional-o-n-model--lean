module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Wall

/-! A lattice plane is located by rounding twice the continuum
coordinate. This permits site and bond planes. The reflected point
in physical coordinates differs by at most one lattice spacing from
its continuum reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Wall

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point point_dist unit unit_pos unit_zero)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped Topology

variable (w : Wall)

def flip (n : ℕ) : Site → Site := axisReflection w.axis (w.height n)

theorem flip_isometry (n : ℕ) : Isometry (w.flip n) := by
  rw [flip,← Normal.axis_mirror]
  exact Normal.mirror_isometry _ _

theorem flip_injective (n : ℕ) : Function.Injective (w.flip n) :=
  (w.flip_isometry n).injective

theorem flip_flip (n : ℕ) (x : Site) : w.flip n (w.flip n x) = x := by
  simp only [flip,← Normal.axis_mirror,Normal.mirror_mirror]

theorem dist_flip (n : ℕ) (x y : Site) :
    dist (point n (w.flip n x)) (point n (w.flip n y)) = dist (point n x) (point n y) := by
  rw [point_dist,point_dist,(w.flip_isometry n).dist_eq]

theorem height_error (n : ℕ) : |(w.height n : ℝ) * unit n - 2*w.center| ≤ unit n := by
  rw [abs_sub_comm,height,abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (unit_pos n))]
  exact (Int.sub_floor_div_mul_lt _ (unit_pos n)).le

theorem point_flip_axis (n : ℕ) (x : Site) :
    point n (w.flip n x) w.axis = (w.height n : ℝ) * unit n - point n x w.axis := by
  change unit n * (w.flip n x w.axis : ℝ) = (w.height n : ℝ) * unit n - unit n * (x w.axis : ℝ)
  rw [flip,axisReflection,Function.update_self,Int.cast_sub]
  ring

theorem point_flip_of_ne (n : ℕ) (x : Site) {i : Fin 3} (hi : i ≠ w.axis) :
    point n (w.flip n x) i = point n x i := by
  change unit n * (w.flip n x i : ℝ) = unit n * (x i : ℝ)
  rw [flip,axisReflection,Function.update_of_ne hi]

theorem gap_flip (n : ℕ) (x : Site) :
    |w.gap (point n (w.flip n x)) + w.gap (point n x)| ≤ unit n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (w.height_error n)
  rw [gap,gap,point_flip_axis,abs_le]
  split <;> constructor <;> linarith only [h₁,h₂]

theorem gap_sub_le_dist (x y : Point 2) : w.gap x - w.gap y ≤ dist x y := by
  have h := norm_le_pi_norm (x - y) w.axis
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at h
  rw [gap,gap,dist_eq_norm]
  split <;> linarith only [h.1,h.2]

theorem dist_cross (n : ℕ) (x y : Site) :
    w.gap (point n x) + w.gap (point n y) - unit n ≤ dist (point n (w.flip n x)) (point n y) := by
  rw [dist_comm]
  linarith only [w.gap_sub_le_dist (point n y) (point n (w.flip n x)),(abs_le.mp (w.gap_flip n x)).2]

private theorem below {n : ℕ} {x : Site} (hx : unit n ≤ w.center - point n x w.axis) :
    2 * x w.axis ≤ w.height n := by
  have h : (2:ℝ) * x w.axis * unit n ≤ (w.height n : ℝ) * unit n := by
    change unit n ≤ w.center - unit n * (x w.axis : ℝ) at hx
    linarith only [hx,(abs_le.mp (w.height_error n)).1,unit_pos n]
  exact_mod_cast le_of_mul_le_mul_right h (unit_pos n)

private theorem above_height {n : ℕ} {x : Site} (hx : unit n ≤ point n x w.axis - w.center) :
    w.height n ≤ 2 * x w.axis := by
  have h : (w.height n : ℝ) * unit n ≤ (2:ℝ) * x w.axis * unit n := by
    change unit n ≤ unit n * (x w.axis : ℝ) - w.center at hx
    linarith only [hx,(abs_le.mp (w.height_error n)).2,unit_pos n]
  exact_mod_cast le_of_mul_le_mul_right h (unit_pos n)

theorem mem_side {n : ℕ} {x : Site} (hx : unit n ≤ w.gap (point n x)) :
    x ∈ side w.axis (w.height n) w.above := by
  cases h : w.above <;> simp [gap,side,h] at hx ⊢
  · exact w.below hx
  · exact w.above_height hx

theorem mem_other {n : ℕ} {x : Site} (hx : unit n ≤ -w.gap (point n x)) :
    x ∈ side w.axis (w.height n) (!w.above) := by
  cases h : w.above <;> simp [gap,side,h] at hx ⊢
  · exact w.above_height hx
  · exact w.below hx

theorem dist_mirror (n : ℕ) (x : Site) :
    dist (point n (w.flip n x)) (w.mirror (point n x)) ≤ unit n := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (unit_pos n).le).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,mirror]
  by_cases hi : i = w.axis
  · subst i
    rw [ite_eq_left rfl,point_flip_axis,sub_sub_sub_cancel_right]
    exact w.height_error n
  rw [ite_eq_right hi,point_flip_of_ne _ _ _ hi,sub_self,abs_zero]
  exact (unit_pos n).le

theorem continuous_mirror : Continuous w.mirror := by
  refine continuous_pi fun i => ?_
  unfold mirror
  by_cases hi : i = w.axis <;> simp only [hi,↓reduceIte] <;> fun_prop

theorem tendsto_flip {α : Type*} {L : Filter α} {n : α → ℕ} {x : α → Site} {a : Point 2}
    (hn : Tendsto n L atTop) (hx : Tendsto (fun j => point (n j) (x j)) L (𝓝 a)) :
    Tendsto (fun j => point (n j) (w.flip (n j) (x j))) L (𝓝 (w.mirror a)) := by
  apply ((w.continuous_mirror.tendsto a).comp hx).congr_dist
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun j => (dist_comm _ _).trans_le (w.dist_mirror (n j) (x j))) (unit_zero hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Wall
end
