module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! A fixed auxiliary point close to a repeated negative leg makes
both exchange terms arbitrarily small. Its distance from the opposite
anchor stays positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open Quad (d F)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {x y u : Point 2}

private theorem dist_cont (x : Point 2) : Continuous (d x) :=
  Quad.d_cont.comp (continuous_const.prodMk continuous_id)

theorem vanish (h : Quad.Data ν S z μ Δ α) (hx : x ≠ u) (hy : y ≠ u) :
    Tendsto (fun w => F ν z x y u w) (𝓝 u) (𝓝 0) := by
  let r := min (d u x) (d u y)
  have hr : 0 < r := lt_min (Quad.d_pos hx.symm) (Quad.d_pos hy.symm)
  have hd := (dist_cont u).tendsto u
  rw [Quad.d_self] at hd
  obtain ⟨C,_,hc⟩ := Quad.single h
  have ht := (((hd.div_const r).rpow_const (.inr h.pos.le)).const_mul C).mul_const
    (powerKernel Δ u x * powerKernel Δ u y)
  rw [zero_div, Real.zero_rpow h.pos.ne', mul_zero, zero_mul] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hd.eventually_le_const (half_pos hr)] with w hw
    apply Quad.nonneg h
    exact ⟨hx, (Quad.beyond hr hw (min_le_left ..)).symm,
      hy, (Quad.beyond hr hw (min_le_right ..)).symm⟩
  · filter_upwards [hd.eventually_le_const (half_pos hr)] with w hw
    have hi : Quad.Cross u w x y :=
      ⟨hx.symm,hy.symm,Quad.beyond hr hw (min_le_left ..),Quad.beyond hr hw (min_le_right ..)⟩
    rw [← Quad.swap h hi]
    exact hc hr hw (min_le_left ..) (min_le_right ..)

theorem near (h : Quad.Data ν S z μ Δ α) (hx : x ≠ u) (hy : y ≠ u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w : Point 2, x ≠ w ∧ y ≠ w ∧ u ≠ w ∧
      F ν z x y w u * powerKernel Δ x u + F ν z x y u w * powerKernel Δ x u <
        ε * powerKernel Δ x w := by
  have ht := (vanish h hx hy).mul_const (powerKernel Δ x u)
  rw [zero_mul] at ht
  have hg : Tendsto (powerKernel Δ x) (𝓝 u) (𝓝 (powerKernel Δ x u)) :=
    ((dist_cont x).tendsto u).rpow_const (.inl (Quad.d_pos hx).ne')
  have hl := (ht.add ht).eventually_lt (hg.const_mul ε)
    (by rw [zero_add]; exact mul_pos he (powerKernel_pos Δ hx))
  have hf : ∀ᶠ w in 𝓝[≠] u, x ≠ w ∧ y ≠ w ∧ u ≠ w ∧
      F ν z x y w u * powerKernel Δ x u + F ν z x y u w * powerKernel Δ x u <
        ε * powerKernel Δ x w := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx.symm),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy.symm), hl.filter_mono nhdsWithin_le_nhds]
      with w hw hwx hwy hh
    refine ⟨Ne.symm hwx, Ne.symm hwy, Ne.symm hw, ?_⟩
    rw [Quad.comm_right ν z x y w u]
    exact hh
  exact hf.exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie
