module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Measure a varying detector expansion after pairing against
one possibly moving test, allowing subexponential price growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Meet Meet.Green
open scoped Topology

variable {I X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter I} {a : I → ℝ}
    {x v y : I → X} {p : I → FormalMultilinearSeries ℝ X X}
    {q : I → FormalMultilinearSeries ℝ X E} {k m : ℕ}

theorem difference (q : FormalMultilinearSeries ℝ X E) {x v : X}
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : ℕ) :
    ‖q i (fun _ => x) - q i (fun _ => v)‖ ≤ (i:ℝ) * ‖q i‖ * ‖x-v‖ := by
  let u (z : X) := fun _ : Fin i => z
  have hu (z : X) : ‖u z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg
    (norm_nonneg _)).mpr fun _ => le_rfl
  have ht := pow_le_one₀ (le_trans (norm_nonneg _) (le_max_left _ _))
    (max_le ((hu x).trans hx) ((hu v).trans hv)) (n := i-1)
  have hh : ‖u x - u v‖ ≤ ‖x - v‖ := hu (x - v)
  refine ((q i).norm_image_sub_le (u x) (u v)).trans ?_
  rw [Fintype.card_fin,mul_comm ‖q i‖ (i:ℝ)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) ht) hh
    (norm_nonneg _) (by positivity)

theorem rate_power (ha : PositiveScale l a) (k : ℕ) :
    (fun s => a s ^ k) =O[l] rate a k :=
  ((scale_rate ha).pow k).congr_right fun s => by rw [rate_pow,one_mul]

theorem rate_pay (ha : PositiveScale l a) (k : ℕ) :
    rate a k =O[l] (fun s => a s ^ k) := by
  have h : rate a 1 =O[l] a := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [ha.pos] with s hp
    rw [Real.norm_of_nonneg (rate_pos _ _ _).le,
      rate,window]
    refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log hp).le
    linarith
  exact (h.pow k).congr_left fun s => by rw [rate_pow,one_mul]

theorem perturb (hq : Controlled l a q)
    (hx : Tendsto x l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (he : (fun s => x s-v s) =O[l] rate a m) :
    (fun s => jet q m x s - jet q m v s) =O[l] rate a (m-1/2) := by
  simp only [jet_eq_sum,← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i s => term q i x s - term q i v s) fun i _ => ?_
  have hu := (hq i (1/2) (by norm_num)).norm_left.const_mul_left (i:ℝ)
  refine IsBigO.trans ?_ ((hu.mul he.norm_left).congr_right fun s => ?_)
  · refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hx.norm.eventually_le_const (by simp : ‖(0:X)‖ < 1),
      hv.norm.eventually_le_const (by simp : ‖(0:X)‖ < 1)] with s hs ht
    exact difference (q s) hs ht i
  rw [rate_mul,sub_eq_add_neg,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
