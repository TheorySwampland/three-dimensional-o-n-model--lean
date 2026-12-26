module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! For a fixed exterior we may first choose the small neighbourhood
in the one-leg hypothesis, and then let the inner leg approach zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {X Y : List (Point 2)} {y : Point 2} {w : Ring.Wall} {H B : ℝ} {d : ℕ}

theorem fixed (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    (ha : Admits H B d X Y) (hd : 4 ≤ d) (hH : H ≤ 1/2)
    (hx : w.gap 0 < 0) (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    Tendsto (fun v => packet ν z Δ B X Y v -
      Odd.response ν z Δ B [0] [] X Y * leg ν z Δ tip v) (𝓝[≠] 0) (𝓝 0) := by
  let R := max 1 |Odd.response ν z Δ B [0] [] X Y|
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,hT⟩ := (unit_tip Δ).compare h hg hu hc ha.pos hH hd
    (le_max_left 1 _ : 1 ≤ R) (half_pos hε)
  obtain ⟨ζ,hζ,hs⟩ := ha.source h hg hc hx hw (le_max_right ..) ht
  obtain ⟨ρ,hρ,hr⟩ := hT ζ hζ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)]
    with v hv hv'
  rw [Real.dist_eq,sub_zero]
  exact (hr ha hs (norm_pos_iff.mpr hv)
    ((dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le)).trans_lt (half_lt_self hε)

theorem one (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hy : y ≠ 0) :
    Tendsto (fun v => leg ν z Δ y v - powerKernel Δ 0 y * leg ν z Δ tip v)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨w,hx,hw⟩ := wall_of_ne hy
  let B := ‖y‖ / 2
  have hB : 0 < B := half_pos (norm_pos_iff.mpr hy)
  have ha : Admits (min (1/2) B) B 4 [] [y] := {
    pos := lt_min (by norm_num) hB
    large := min_le_right ..
    lengthX := by decide
    lengthY := le_rfl
    left := by simp
    right := by simpa only [List.forall_mem_singleton] using half_lt_self (norm_pos_iff.mpr hy)
    plain := by simp }
  have ht := fixed h hg hu hc ha le_rfl (min_le_left ..) hx (by simpa using hw)
  have hf := factor_pos Δ hB
  rw [← mul_zero (2 * factor Δ B)]
  refine (ht.const_mul (2 * factor Δ B)).congr fun v => ?_
  simp only [packet,response_one h.toRegular hg,leg,List.cons_append,List.nil_append,
    Cloud.joint_pair h hg hu hy.symm]
  rw [mul_sub, ← mul_div_assoc,mul_div_cancel₀ _ (by positivity : 2 * factor Δ B ≠ 0),
    ← mul_assoc,mul_div_cancel₀ _ (by positivity : 2 * factor Δ B ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
