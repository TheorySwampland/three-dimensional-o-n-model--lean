module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Wall.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A fixed nonzero exterior point admits one neighborhood and one
separating wall for the moving single-leg comparison. The limiting
coefficient uses the covariance at the original exterior point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {a : Point 2}

private theorem response_one_continuous (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    (B : ℝ) (ha : a ≠ 0) :
    ContinuousAt (fun p : Point 2 × Point 2 =>
      Odd.response ν z Δ B [p.1] [] [] [p.2]) (0,a) := by
  have hk : ContinuousAt (fun p : Point 2 × Point 2 => powerKernel Δ p.1 p.2) (0,a) :=
    (radius_continuous.comp (continuous_fst.sub continuous_snd)).continuousAt.rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr ha.symm)).ne')
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.1 ≠ p.2 :=
    (continuous_fst.continuousAt.ne_iff_eventually_ne continuous_snd.continuousAt).mp ha.symm
  refine (hk.div_const (2 * factor Δ B)).congr ?_
  filter_upwards [he] with p hp
  rw [response_one h.toRegular hg, List.nil_append, Cloud.joint_pair h hg hu hp]

private theorem one_wall_near (ha : a ≠ 0) :
    ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), ∃ w : Ring.Wall,
      w.gap p.1 < 0 ∧ ∀ x ∈ [] ++ [p.2], 0 < w.gap x := by
  obtain ⟨w,hx,hy⟩ := wall_of_ne ha
  have h₁ := ((w.gap_continuous.comp continuous_fst).tendsto ((0 : Point 2),a)).eventually_lt_const hx
  have h₂ := ((w.gap_continuous.comp continuous_snd).tendsto ((0 : Point 2),a)).eventually_const_lt hy
  filter_upwards [h₁,h₂] with p hp hq
  exact ⟨w,hp,by rw [List.nil_append, List.forall_mem_singleton]; exact hq⟩

theorem moving_one (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {a : Point 2} (ha : a ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 => leg ν z Δ p.2 p.1 -
      powerKernel Δ 0 a * leg ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  let B := ‖a‖ / 2
  have hB : 0 < B := half_pos (norm_pos_iff.mpr ha)
  have hH : 0 < min (1/2) B := lt_min (by norm_num) hB
  have had : ∀ᶠ u in 𝓝 a, Admits (min (1/2) B) B 4 [] [u] := by
    filter_upwards [(continuous_norm.tendsto a).eventually_const_lt
      (half_lt_self (norm_pos_iff.mpr ha))] with u hu
    exact ⟨hH, min_le_right .., by decide, le_rfl, by simp,
      by simpa only [List.forall_mem_singleton] using hu, by simp⟩
  have ht := moving h hg hu hc (a := a) (X := fun _ => []) (Y := fun u => [u])
    hH (d := 4) le_rfl (min_le_left ..) had (one_wall_near ha)
    (response_one_continuous h hg hu B ha)
  have hf := (mul_pos zero_lt_two (factor_pos Δ hB)).ne'
  rw [← mul_zero (2 * factor Δ B)]
  refine (ht.const_mul (2 * factor Δ B)).congr fun p => ?_
  simp only [packet, response_one h.toRegular hg, leg, List.cons_append, List.nil_append,
    Cloud.joint_pair h hg hu ha.symm]
  rw [mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hf, ← mul_assoc, mul_div_cancel₀ _ hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
