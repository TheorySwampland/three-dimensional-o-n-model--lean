module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! For a fixed exterior choose the cutoff before the inner leg
moves. A single negative exterior leg gives the two-point multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Pole (Admits tip wall_of_ne)
open scoped Topology

variable {U : Tail} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {X Y : List (Point 2)} {y : Point 2} {w : Ring.Wall} {H B : ℝ} {d : ℕ}

theorem fixed_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    (ha : Admits H B d X Y) (hd : 4 ≤ d) (hH : H ≤ 1/2)
    (hx : w.gap 0 < 0) (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    Tendsto (fun v => packetAt U ν z Γ B X Y v -
      responseAt U ν z Γ B [0] [] X Y * legAt U ν z Γ tip v) (approach Γ K) (𝓝 0) := by
  let R := max 1 |responseAt U ν z Γ B [0] [] X Y|
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,hT⟩ := Leg.compare_at (unit_tip_at h) h hK ha.pos hH hd
    (le_max_left 1 _ : 1 ≤ R) (half_pos hε)
  obtain ⟨ζ,hζ,hs⟩ := source_at ha h hx hw (le_max_right ..) ht
  obtain ⟨ρ,hρ,hr⟩ := hT ζ hζ
  filter_upwards [(approach_le Γ K) self_mem_nhdsWithin,
    (approach_le Γ K) (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)),
    admissible Γ K] with v hv hv' hvK
  rw [Real.dist_eq,sub_zero]
  exact (hr ha hs (norm_pos_iff.mpr hv)
    ((dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le) hvK).trans_lt (half_lt_self hε)

theorem one_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K) (hy : y ≠ 0) :
    Tendsto (fun v => legAt U ν z Γ y v - Γ.kernel 0 y * legAt U ν z Γ tip v)
      (approach Γ K) (𝓝 0) := by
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
  have ht := fixed_at h hK ha le_rfl (min_le_left ..) hx (by simpa using hw)
  have hf := Γ.pos hB
  rw [← mul_zero (2 * Γ.rate B)]
  refine (ht.const_mul (2 * Γ.rate B)).congr fun v => ?_
  simp only [packetAt,response_one_at U h.toSeparatedBound Γ,legAt,List.cons_append,List.nil_append,
    h.joint_pair hy.symm]
  rw [mul_sub, ← mul_div_assoc,mul_div_cancel₀ _ (by positivity : 2 * Γ.rate B ≠ 0),
    ← mul_assoc,mul_div_cancel₀ _ (by positivity : 2 * Γ.rate B ≠ 0)]

theorem fixed (h : Sample ν S z μ Δ U)
    (ha : Admits H B d X Y) (hd : 4 ≤ d) (hH : H ≤ 1/2)
    (hx : w.gap 0 < 0) (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    Tendsto (fun v => packet U ν z Δ B X Y v -
      response U ν z Δ B [0] [] X Y * leg U ν z Δ tip v) (𝓝[≠] 0) (𝓝 0) := by
  rw [← approach_power h.toRegular]
  exact fixed_at h.general (by norm_num : (0 : ℝ) < 16) ha hd hH hx hw

theorem one (h : Sample ν S z μ Δ U) (hy : y ≠ 0) :
    Tendsto (fun v => leg U ν z Δ y v - powerKernel Δ 0 y * leg U ν z Δ tip v)
      (𝓝[≠] 0) (𝓝 0) := by
  rw [← approach_power h.toRegular]
  exact one_at h.general (by norm_num : (0 : ℝ) < 16) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
