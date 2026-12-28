module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Decay

/-! The true lattice heat vectors tolerate a sublinear displacement
of the cut whenever its limiting physical time is positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

open Filter
open scoped Topology

theorem estimate (n k : ℕ) (x : State) :
    ((n:ℝ)+1) * dist (evolve n x) (evolve (n+k) x) ^ 2 ≤ (k:ℝ) * ‖x‖^2 := by
  have hb : dist (evolve n x) (evolve (n+k) x) ^ 2 ≤
      ‖evolve n x‖^2 - ‖evolve (n+k) x‖^2 := by
    rw [add]
    exact loss _ _
  refine (mul_le_mul_of_nonneg_left (hb.trans (several n k x)) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((single n x).trans (sub_le_self _ (sq_nonneg _))) (by positivity)

theorem weight_le (n k : ℕ) (x : State) :
    min (n:ℝ) k * dist (evolve n x) (evolve k x) ^ 2 ≤ |(n:ℝ)-k| * ‖x‖^2 := by
  have h (a b : ℕ) (hab : a ≤ b) :
      (a:ℝ) * dist (evolve a x) (evolve b x) ^ 2 ≤ |(a:ℝ)-b| * ‖x‖^2 := by
    have hu := estimate a (b-a) x
    rw [Nat.add_sub_of_le hab,Nat.cast_sub hab] at hu
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg _)).trans hu
  rcases le_total n k with hv | hv
  · rw [min_eq_left (by exact_mod_cast hv : (n:ℝ) ≤ k)]
    exact h n k hv
  · rw [min_eq_right (by exact_mod_cast hv : (k:ℝ) ≤ n),dist_comm,abs_sub_comm]
    exact h k n hv

variable {ι : Type*} {l : Filter ι} {N u v : ι → ℕ} {x : ι → State} {B t : ℝ}

theorem stable (hn : Tendsto N l atTop) (ht : 0 < t)
    (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 t))
    (hv : Tendsto (fun i => (v i : ℝ) / N i) l (𝓝 t))
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ B) :
    Tendsto (fun i => dist (evolve (u i) (x i)) (evolve (v i) (x i))) l (𝓝 0) := by
  let δ (i : ι) := dist (evolve (u i) (x i)) (evolve (v i) (x i))
  have hm := hu.min hv
  rw [min_self] at hm
  have hd := ((hu.sub hv).abs.mul_const (B^2)).div hm ht.ne'
  rw [sub_self,abs_zero,zero_mul,zero_div] at hd
  have hs : Tendsto (fun i => δ i ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hd
    filter_upwards [hb,hm.eventually_const_lt ht,hn.eventually_gt_atTop 0] with i hi hi' hni
    have hp : 0 < (N i:ℝ) := by exact_mod_cast hni
    rw [Pi.div_apply,le_div_iff₀ hi',mul_comm,min_div_div_right hp.le,div_mul_eq_mul_div,
      ← sub_div,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((weight_le _ _ _).trans ?_) hp.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi _) (abs_nonneg _)
  simpa only [δ,Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hs.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane
end
