module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Below
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Below three halves a nonzero leading vector and a zero root
gradient would satisfy every condition of the sphere comparison.
Hence the leading vector must vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum pair price price_nonneg)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem Leading.lower (h : Leading v x d z) (h₁ : 1 ≤ d) (h₂ : d < 3/2)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : z = 0 := by
  by_contra hn
  have h₀ : 0 ≤ d := zero_le_one.trans h₁
  have hd : d < 3 := by linarith only [h₂]
  obtain ⟨f,hf⟩ := table v x
  have hs : Sphere (pair v x x) (report hj v x f) d (‖z‖^2) := by
    refine ⟨h.correlation h₀ hd he hj a,h.decay h₀ hd he hj a,?_,?_,?_,?_⟩
    · have ht : Tendsto (fun M : ℕ => 8*M) atTop atTop :=
        tendsto_id.const_mul_atTop' (by norm_num : 0 < 8)
      refine ((balance hj hz hf).comp ht).congr fun M => ?_
      rw [Function.comp_apply,region_pair,sphere_screen,sum_sub_distrib]
      congr 1
      rw [region,Submodule.coe_sum,map_sum,inner_sum]
      rfl
    · refine ⟨3*‖x.val‖*price v x 4,
        mul_nonneg (by positivity) (price_nonneg v x 4),fun M n i hn hi => ?_⟩
      exact report_out hj hf hn hi
    · intro κ ε hε
      exact h.report_in hj h₁ h₂ he a hf κ hε
    refine ⟨‖z‖+1,by positivity,?_⟩
    filter_upwards [(h.sharp hd he hf).norm.eventually (gt_mem_nhds (lt_add_one ‖z‖)),
      eventually_ge_atTop 1] with M hM hM₁ D V hV
    have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
    have hr : 0 < (Model.ball M).val := (Model.ball M).property
    have hb : ‖sphere (v := v) hj f M‖ ≤ (‖z‖+1) * (M:ℝ)^(-d) := by
      rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hM
      have hq := Real.rpow_le_rpow hm.le (show (M:ℝ) ≤ (Model.ball M).val by
        change (M:ℝ) ≤ 2*((M:ℝ)+1)
        linarith only [hm]) h₀
      rw [sphere,LinearIsometry.norm_map,Real.rpow_neg hm.le,← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hm d)]
      refine (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans ?_
      rw [mul_comm]
      exact hM.le
    have hsum : ∑ i ∈ V, report hj v x f M i =
        ⟪sphere (v := v) hj f M,
          lift v (∑ i ∈ V, (shiftMap v.fixed v.homogeneous i x).val)⟫ := by
      rw [map_sum,inner_sum]
      rfl
    rw [hsum]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hb ((lift_norm v _).trans ?_)
      (norm_nonneg _) (by positivity))
    exact Real.le_sqrt_of_sq_le (volume v x hV)
  exact hs.false h₁ h₂ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
