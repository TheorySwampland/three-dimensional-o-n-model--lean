module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Outside
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The square of a sum of translates is bounded by its number of
sites and one row of covariances. The report on the inner sphere
decays with the energy of the leading vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum pair)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap shiftMap_add shift_preserves)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem shift_pair (v : Model Q Δ m A) (x : regular v.fixed) (i j : Site) :
    ⟪(shiftMap v.fixed v.homogeneous i x).val,(shiftMap v.fixed v.homogeneous j x).val⟫ =
      pair v x x (j-i) := by
  let E : Hilbert v.q →ₗᵢ[ℝ] Hilbert v.q :=
    Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift i) (shift_preserves v.homogeneous i)
  have h := E.inner_map_map x.val (shiftMap v.fixed v.homogeneous (j-i) x).val
  change ⟪(shiftMap v.fixed v.homogeneous i x).val,
    (shiftMap v.fixed v.homogeneous i (shiftMap v.fixed v.homogeneous (j-i) x)).val⟫ = _ at h
  rwa [← LinearMap.comp_apply,← shiftMap_add,add_sub_cancel] at h

theorem region_pair (v : Model Q Δ m A) (x : regular v.fixed) (D : ℕ) :
    ⟪x.val,(region v.fixed v.homogeneous x D).val⟫ = ∑ i ∈ box D, pair v x x i := by
  rw [region,Submodule.coe_sum,inner_sum]
  rfl

theorem volume (v : Model Q Δ m A) (x : regular v.fixed) {D : ℕ} {V : Finset Site}
    (hV : V ⊆ box D) :
    ‖∑ i ∈ V, (shiftMap v.fixed v.homogeneous i x).val‖^2 ≤
      V.card * ∑ k ∈ box (2*D), |pair v x x k| := by
  rw [← real_inner_self_eq_norm_sq,sum_inner,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i hi => ?_
  rw [inner_sum]
  simp only [shift_pair]
  have hi' := Critical.mem_box_norm.mp (hV hi)
  have hinj : Function.Injective (fun j : Site => j-i) := sub_left_injective
  refine (sum_le_sum fun j _ => le_abs_self (pair v x x (j-i))).trans ?_
  rw [← sum_image (f := fun k => |pair v x x k|) (g := fun j => j-i) (s := V)
    (fun a _ b _ h => hinj h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  refine Critical.mem_box_norm.mpr ((norm_sub_le j i).trans ?_)
  push_cast
  linarith only [hi',Critical.mem_box_norm.mp (hV hj)]

theorem box_size (D : ℕ) : ((box D).card:ℝ) ≤ 8*((D:ℝ)+1)^3 := by
  rw [box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(D:ℝ)+1 ≤ 2*((D:ℝ)+1) by linarith) 3).trans_eq ?_
  ring

theorem region_norm (v : Model Q Δ m A) (x : regular v.fixed) (D : ℕ) :
    ‖(region v.fixed v.homogeneous x D).val‖^2 ≤
      8*((D:ℝ)+1)^3 * ∑ k ∈ box (2*D), |pair v x x k| := by
  have h := volume v x (subset_refl (box D))
  rw [← Submodule.coe_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (box_size D) (sum_nonneg fun _ _ => abs_nonneg _))

theorem Leading.screen_decay (h : Leading v x d z) (h₀ : 0 ≤ d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    ∃ B ≥ (0:ℝ), ∀ᶠ D : ℕ in atTop,
      ‖screen (v := v) hj f D‖ ≤ B * ((D:ℝ)+1)^(-d) := by
  have ht : Tendsto (fun D : ℕ => D/8) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have hs := ((h.sharp hd he hf).norm.comp ht).eventually
    (gt_mem_nhds (lt_add_one ‖z‖))
  refine ⟨4^d*(‖z‖+1),by positivity,?_⟩
  filter_upwards [hs] with D hD
  let r := (Model.ball (D/8)).val
  have hr : 0 < r := (Model.ball (D/8)).property
  have hq : (D:ℝ)+1 ≤ 4*r := by
    change (D:ℝ)+1 ≤ 4*(2*(((D/8:ℕ):ℝ)+1))
    exact_mod_cast (show D+1 ≤ 4*(2*(D/8+1)) by omega)
  have hw := Real.rpow_le_rpow (by positivity) hq h₀
  rw [Real.mul_rpow (by norm_num) hr.le] at hw
  rw [Function.comp_apply,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hD
  rw [screen,LinearIsometry.norm_map,Real.rpow_neg (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left hD.le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) d)
  refine le_trans (le_of_eq ?_) h₄
  ring

theorem boxes : Tendsto (fun D : ℕ => box D) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b h i hi => ?_) fun i => ?_
  · exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hi).trans (by exact_mod_cast h))
  obtain ⟨n,hn⟩ := exists_nat_ge ‖i‖
  exact ⟨n,Critical.mem_box_norm.mpr hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
