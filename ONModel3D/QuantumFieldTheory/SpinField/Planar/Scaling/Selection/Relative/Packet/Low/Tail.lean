module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The covariance of a potential below energy three has an exact
power tail. Its coefficient is the squared norm of the leading
vector, whatever the direction of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum partial_norm pair rough price price_nonneg)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Meet.Restart.Layer (shiftMap shiftMap_apply)
open Meet.Restart.Layer (slice_summable slice_hasSum)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

def cut (i : Site) : ℕ := ⌊(1+‖i‖)/16⌋₊

theorem cut_spec {i : Site} (h : 32 < 1+‖i‖) :
    (Model.ball (cut i)).val + (Model.ball (cut i)).val < ‖i‖ ∧
      1+‖i‖ ≤ 32*((cut i:ℝ)+1) := by
  have hu : (cut i:ℝ) ≤ (1+‖i‖)/16 := Nat.floor_le (by positivity)
  have hl : (1+‖i‖)/16 < (cut i:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · change 2*((cut i:ℝ)+1) + 2*((cut i:ℝ)+1) < ‖i‖
    linarith only [hu,h]
  linarith only [hl,Nat.cast_nonneg (α := ℝ) (cut i)]

theorem norm_top : Tendsto (fun i : Site => ‖i‖) cofinite atTop := by
  rw [← cocompact_eq_cofinite]
  exact tendsto_norm_cocompact_atTop

theorem cut_top : Tendsto cut cofinite atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_atTop_add_const_left _ 1 norm_top).atTop_div_const (by norm_num))

private theorem step (h : Joint Q) (hz : Eigen (magneticExtension (normalizedKernel Q)) Δ d z)
    {N : ℕ} {f : (↥(box N) → A) → ℝ}
    (hf : (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) f) {i : Site}
    (hi : (Model.ball N).val + (Model.ball N).val < ‖i‖) :
    |pair v x x i - ⟪insertion v.system h z (-embed i) unit,lift v x.val⟫| ≤
      (2*‖x.val‖+‖z‖) * (price v x 7 / ((N:ℝ)+1)^7) +
      ‖(v.cylinder f).read v.system - ((Model.ball N).val^d)⁻¹ • z‖ *
        ‖(v.cylinder f).read v.system‖ := by
  let y := partialSum v x N
  let e := insertion v.system h z (-embed i) unit
  let P := price v x 7 / ((N:ℝ)+1)^7
  have hP : ‖(x-y).val‖ ≤ P := Field.Plane.tail v x N 7
  have h₁ : |pair v x (x-y) i| ≤ ‖x.val‖ * P :=
    (rough v x (x-y) i).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  have h₂ : |pair v (x-y) y i| ≤ P * ‖x.val‖ :=
    (rough v (x-y) y i).trans (mul_le_mul hP (partial_norm v x N) (norm_nonneg _)
      ((norm_nonneg _).trans hP))
  have h₃ : |⟪e,lift v (x-y).val⟫| ≤ ‖z‖ * P := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ((lift_norm v _).trans hP)
      (norm_nonneg _) (norm_nonneg _))
    rw [insertion_norm,show unit.val = 1 from rfl,one_pow,inv_one,one_mul]
  have h₄ := compare h v hz f i hi
  rw [← hf] at h₄
  have h₅ : pair v x x i - ⟪e,lift v x.val⟫ =
      pair v x (x-y) i + pair v (x-y) y i - ⟪e,lift v (x-y).val⟫ +
        (pair v y y i - ⟪e,lift v y.val⟫) := by
    simp only [pair,map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right]
    ring
  rw [h₅]
  have h₆ := abs_add_le (pair v x (x-y) i + pair v (x-y) y i - ⟪e,lift v (x-y).val⟫)
    (pair v y y i - ⟪e,lift v y.val⟫)
  have h₇ := abs_sub (pair v x (x-y) i + pair v (x-y) y i) ⟪e,lift v (x-y).val⟫
  have h₈ := abs_add_le (pair v x (x-y) i) (pair v (x-y) y i)
  have h₉ : |pair v y y i - ⟪e,lift v y.val⟫| ≤ _ := h₄
  linarith only [h₁,h₂,h₃,h₆,h₇,h₈,h₉]

theorem Leading.correlation (h : Leading v x d z) (h₀ : 0 ≤ d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z) :
    Tendsto (fun i : Site => radius (embed i)^(2*d) * pair v x x i) cofinite
      (𝓝 (‖z‖^2)) := by
  obtain ⟨f,hf⟩ := table v x
  let R (N : ℕ) := (v.cylinder (f N)).read v.system
  let r (N : ℕ) := (Model.ball N).val
  let C := (2*‖x.val‖+‖z‖) * price v x 7
  have hC : 0 ≤ C := mul_nonneg (by positivity) (price_nonneg v x 7)
  let K (N : ℕ) := (32:ℝ)^6 * (64*C/((N:ℝ)+1) + ‖r N^d • R N - z‖ * ‖r N^d • R N‖)
  have hK : Tendsto (fun i => K (cut i)) cofinite (𝓝 0) := by
    have h₁ := h.sharp hd he hf
    have h₂ := (h₁.sub_const z).norm.mul h₁.norm
    rw [sub_self,norm_zero,zero_mul] at h₂
    have h₃ : Tendsto (fun N : ℕ => 64*C/((N:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h₄ := (h₃.add h₂).const_mul ((32:ℝ)^6)
    rw [add_zero,mul_zero] at h₄
    exact h₄.comp cut_top
  have hs := signal_low hj a h₀ h.mode h.lowest x
  rw [h.read h.mode a,real_inner_self_eq_norm_sq] at hs
  have hr : Tendsto (fun i : Site => radius (embed i)) cofinite atTop :=
    tendsto_atTop_mono (fun i => (embed_norm i).symm.le.trans (Collision.norm_le_radius _)) norm_top
  have hm : Tendsto (fun i : Site => -embed i) cofinite (comap radius atTop) := by
    rw [tendsto_comap_iff]
    exact hr.congr fun i => (Geometry.radius_neg _).symm
  have ht := hs.comp hm
  have hl := squeeze_zero_norm' (f := fun i : Site => radius (embed i)^(2*d) *
    (pair v x x i - ⟪insertion v.system hj z (-embed i) unit,lift v x.val⟫)) ?_ hK
  · have hh := hl.add ht
    rw [zero_add] at hh
    refine hh.congr fun i => ?_
    simp only [Function.comp_apply,Geometry.radius_neg]
    ring
  filter_upwards [norm_top.eventually (eventually_gt_atTop 31)] with i hi
  obtain ⟨hc,hc'⟩ := cut_spec (i := i) (by linarith only [hi])
  let N := cut i
  have hp : 0 < r N := (Model.ball N).property
  have hq : 1 ≤ r N := ball_one N
  have hb : 0 ≤ radius (embed i) := Real.sqrt_nonneg _
  have h₁ : radius (embed i) ≤ 32 * r N := by
    refine (Collision.Ring.radius_le_two_norm _).trans ?_
    rw [embed_norm]
    change 2*‖i‖ ≤ 32*(2*((N:ℝ)+1))
    linarith only [hc']
  have h₂ : radius (embed i)^(2*d) ≤ (32:ℝ)^6 * (r N^d * r N^d) := by
    refine (Real.rpow_le_rpow hb h₁ (by linarith only [h₀])).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le,← Real.rpow_add hp,two_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show d+d ≤ ((6:ℕ):ℝ) by push_cast; linarith only [hd])).trans_eq ?_
    exact Real.rpow_natCast _ _
  have h₃ : r N^d * r N^d ≤ 64*((N:ℝ)+1)^6 := by
    rw [← Real.rpow_add hp]
    refine (Real.rpow_le_rpow_of_exponent_le hq
      (show d+d ≤ ((6:ℕ):ℝ) by push_cast; linarith only [hd])).trans_eq ?_
    rw [Real.rpow_natCast]
    change (2*((N:ℝ)+1))^6 = _
    ring
  have h₄ := step hj (mem_eigen.mp h.mode.1) (hf N) hc
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hb _)]
  refine (mul_le_mul h₂ h₄ (abs_nonneg _) (by positivity)).trans ?_
  have h₅ : r N^d * r N^d * (‖R N - (r N^d)⁻¹ • z‖ * ‖R N‖) =
      ‖r N^d • R N - z‖ * ‖r N^d • R N‖ := by
    have hp' := Real.rpow_pos_of_pos hp d
    have he : r N^d • R N - z = r N^d • (R N - (r N^d)⁻¹ • z) := by
      rw [smul_sub,smul_inv_smul₀ hp'.ne']
    rw [he,norm_smul,norm_smul,Real.norm_of_nonneg hp'.le]
    ring
  have h₆ : r N^d * r N^d * ((2*‖x.val‖+‖z‖) * (price v x 7 / ((N:ℝ)+1)^7)) ≤
      64*C/((N:ℝ)+1) := by
    refine (mul_le_mul_of_nonneg_right h₃ (by
      have := price_nonneg v x 7
      positivity)).trans_eq ?_
    unfold C
    field_simp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add,h₅]
  exact add_le_add_left h₆ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
