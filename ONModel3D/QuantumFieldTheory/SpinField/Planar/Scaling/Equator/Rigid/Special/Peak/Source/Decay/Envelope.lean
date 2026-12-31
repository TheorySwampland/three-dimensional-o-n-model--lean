module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic decay envelope survives convolution by the
physical sensor. The price is independent of the support.
Dividing out the density gives a bounded integrand per leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (radius)
open scoped Topology ENNReal

def ratio (f : Point 2 → ℝ) (x : Point 2) := f x / density x

structure Hollow {m : ℕ} (δ M : ℝ) (z : Config 2 m) (f : Point 2 → ℝ) : Prop where
  size : δ ∈ Ioc (0:ℝ) 1
  positive : 0 < M
  fixed : Pairwise fun i j => δ ≤ dist (z i) (z j)
  away : ∀ i y, f y ≠ 0 → δ ≤ dist (z i) y
  measurable : Measurable f
  bound : ∀ y, |f y| ≤ M * density y

variable {δ R M B L β ρ : ℝ} {m n : ℕ} {z : Config 2 m} {f : Point 2 → ℝ}

theorem Hollow.injective (h : Hollow δ M z f) : Function.Injective z := by
  intro i j he
  by_contra hn
  have ht : δ ≤ dist (z i) (z j) := h.fixed hn
  rw [he,dist_self] at ht
  exact h.size.1.not_ge ht

theorem Hollow.bounded (h : Hollow δ M z f) (x : Point 2) : |ratio f x| ≤ M := by
  rw [ratio,abs_div,abs_of_pos (Decay.positive _)]
  exact (div_le_iff₀ (Decay.positive _)).mpr (h.bound _)

theorem Hollow.measurable_ratio (h : Hollow δ M z f) : Measurable (ratio f) :=
  h.measurable.div smooth.measurable

theorem ratio_product (f : Point 2 → ℝ) (x : Config 2 n) (H : ℝ) :
    product x * (H * ∏ i, ratio f (x i)) = H * ∏ i, f (x i) := by
  rw [mul_left_comm,product,← Finset.prod_mul_distrib]
  exact congrArg (H * ·) (Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (Decay.positive _).ne')

theorem ratio_tracks {u : Ultrafilter ℕ} {g : ℕ → Point 2 → ℝ}
    (h : tracks u g f) : tracks u (fun i => ratio (g i)) (ratio f) :=
  fun y x hx => (h y x hx).div ((smooth.tendsto y).comp hx) (Decay.positive _).ne'

theorem shift (x y : Point 2) (hy : ‖y‖ ≤ 1) : density (x+y) ≤ 64 * density x := by
  have h₁ : radius x ≤ 2*(radius (x+y)+1) := by
    have ht := norm_sub_le (x+y) y
    rw [add_sub_cancel_right] at ht
    linarith only [Collision.Ring.radius_le_two_norm x,ht,hy,Collision.norm_le_radius (x+y)]
  have h₂ : 1 + radius x ^ 2/4 ≤ 8*(1+radius (x+y)^2/4) := by
    have ht := (norm_nonneg _).trans (Collision.norm_le_radius x)
    linarith only [pow_le_pow_left₀ ht h₁ 2, sq_nonneg (radius (x+y)-1)]
  unfold density Equator.Quiet.Sphere.weight
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_neg (by positivity),
    rpow_neg (by positivity),rpow_natCast,rpow_natCast]
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity)]
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + radius x ^ 2/4) h₂ 2
  field_simp
  linarith only [h₃]

theorem Hollow.spread (h : Hollow (2*δ) M z f) (hρ : 0 < ρ) (hr : ρ ≤ δ) :
    Hollow δ (M*64) z (Cloud.spread ρ f) := by
  have hd := hρ.trans_le hr
  have hv : δ ≤ 1 := by linarith only [hd,h.size.2]
  refine ⟨⟨hd,hv⟩,mul_pos h.positive (by norm_num),fun _ _ hij =>
    le_trans (by linarith only [hd]) (h.fixed hij),?_,spread_measurable _ h.measurable,?_⟩
  · intro i x hx
    obtain ⟨y,hy,hne⟩ := spread_active hρ hx
    have he := (h.away i _ hne).trans (dist_triangle _ x _)
    rw [dist_comm x (x+y),dist_eq_norm (x+y),add_sub_cancel_left] at he
    linarith only [he,hy,hr]
  intro x
  rw [← sub_zero (Cloud.spread ρ f x),mul_assoc]
  refine spread_close hρ h.measurable _ _ fun y hy => ?_
  rw [sub_zero]
  exact (h.bound _).trans (mul_le_mul_of_nonneg_left (shift x y
    (hy.le.trans (hr.trans hv))) h.positive.le)

theorem Hollow.moment (h : Hollow δ M z f) (hβ : β ∈ Ioo (1/2:ℝ) (3/4))
    (hB : 0 < B) (hL : 0 < L) {W : Config 2 n → ℝ}
    (hm : AEStronglyMeasurable (fun x => W x * ∏ i, ratio f (x i)) (points n))
    (hw : ∀ x, Apart δ z x → |W x| ≤ B * L^n * ∏ i, near x i ^ (-β)) :
    Second (points n) (second β (B * (L*M)^n) n)
      (fun x => W x * ∏ i, ratio f (x i)) := by
  have hp := h.positive
  refine Decay.moment hβ (by positivity) hm ?_
  intro x hx
  by_cases he : (∏ i, ratio f (x i)) = 0
  · rw [he,mul_zero,abs_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
      (rpow_pos_of_pos (near_pos hx i) _).le)
  have ha : Apart δ z x := by
    refine ⟨h.size,h.fixed,hx,fun i j => h.away i _ (fun hj => he ?_)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ratio,hj,zero_div])
  have hv : |∏ i, ratio f (x i)| ≤ M^n := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h.bounded (x i))).trans_eq
      (Fin.prod_const _ _)
  rw [abs_mul]
  exact (mul_le_mul (hw x ha) hv (abs_nonneg _) ((abs_nonneg _).trans (hw x ha))).trans_eq
    (by rw [mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
