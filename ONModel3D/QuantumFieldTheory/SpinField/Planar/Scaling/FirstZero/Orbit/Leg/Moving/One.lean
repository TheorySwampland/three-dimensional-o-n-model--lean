module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Moving.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.One

/-! For a moving single exterior point the comparison coefficient is
the covariance at its limiting position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Pole (Admits tip)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail} {a : Point 2}

private theorem response_one_continuous_at (h : SampleAt ν S z μ Γ U)
    (B : ℝ) (ha : a ≠ 0) :
    ContinuousAt (fun p : Point 2 × Point 2 =>
      responseAt U ν z Γ B [p.1] [] [] [p.2]) (0,a) := by
  have hk : ContinuousAt (fun p : Point 2 × Point 2 => Γ.kernel p.1 p.2) (0,a) :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr ha.symm))).comp
      (f := fun p : Point 2 × Point 2 => Critical.Interaction.radius (p.1 - p.2))
      (x := (0,a)) (radius_continuous.comp (continuous_fst.sub continuous_snd)).continuousAt
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.1 ≠ p.2 :=
    (continuous_fst.continuousAt.ne_iff_eventually_ne continuous_snd.continuousAt).mp ha.symm
  refine (hk.div_const (2 * Γ.rate B)).congr ?_
  filter_upwards [he] with p hp
  rw [response_one_at U h.toSeparatedBound Γ, List.nil_append, h.joint_pair hp]

theorem moving_one_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    {a : Point 2} (ha : a ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 => legAt U ν z Γ p.2 p.1 -
      Γ.kernel 0 a * legAt U ν z Γ tip p.1) (approach Γ K ×ˢ 𝓝 a) (𝓝 0) := by
  let B := ‖a‖ / 2
  have hB : 0 < B := half_pos (norm_pos_iff.mpr ha)
  have hH : 0 < min (1/2) B := lt_min (by norm_num) hB
  have had : ∀ᶠ u in 𝓝 a, Admits (min (1/2) B) B 4 [] [u] := by
    filter_upwards [(continuous_norm.tendsto a).eventually_const_lt
      (half_lt_self (norm_pos_iff.mpr ha))] with u hu
    exact ⟨hH, min_le_right .., by decide, le_rfl, by simp,
      by simpa only [List.forall_mem_singleton] using hu, by simp⟩
  have ht := moving_at h hK (a := a) (X := fun _ => []) (Y := fun u => [u])
    hH (d := 4) le_rfl (min_le_left ..) had (Pole.one_wall_near ha)
    (response_one_continuous_at h B ha)
  have hf := (mul_pos zero_lt_two (Γ.pos hB)).ne'
  rw [← mul_zero (2 * Γ.rate B)]
  refine (ht.const_mul (2 * Γ.rate B)).congr fun p => ?_
  simp only [packetAt, response_one_at U h.toSeparatedBound Γ, legAt, List.cons_append, List.nil_append,
    h.joint_pair ha.symm]
  rw [mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hf, ← mul_assoc, mul_div_cancel₀ _ hf]

theorem moving_one (h : Sample ν S z μ Δ U) {a : Point 2} (ha : a ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 => leg U ν z Δ p.2 p.1 -
      powerKernel Δ 0 a * leg U ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ht := moving_one_at h.general (by norm_num : (0:ℝ) < 16) ha
  rw [approach_power h.toRegular] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
