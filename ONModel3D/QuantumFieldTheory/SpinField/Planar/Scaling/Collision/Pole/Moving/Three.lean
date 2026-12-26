module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Three.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry

/-! The moving exterior positive leg stays strictly between the two
fixed centers. The same separation radius and the same wall work on
a neighborhood of its limiting position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {a y : Point 2}

private theorem near_three_admits (ha : a ≠ 0) (hy : y ≠ 0) (hne : a ≠ y) :
    ∃ B : ℝ, 0 < B ∧ B ≤ 1/2 ∧ ∀ᶠ u in 𝓝 a, Admits B B 5 [u] [y,y] := by
  obtain ⟨B, hB, ht⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/2)
    (lt_min (norm_pos_iff.mpr ha) (lt_min (norm_pos_iff.mpr hy) (dist_pos.mpr hne))))
  simp only [lt_min_iff] at ht
  have hd : B/4 < dist a y := by linarith only [ht.2.2.2, hB]
  refine ⟨B, hB, ht.1.le, ?_⟩
  have hh : Continuous (fun u : Point 2 => dist u y) := continuous_id.dist continuous_const
  filter_upwards [(continuous_norm.tendsto a).eventually_const_lt ht.2.1,
    (hh.tendsto a).eventually_const_lt hd]
    with u hu hud
  exact ⟨hB, le_rfl, by simp, le_rfl, by simp [hu], by simp [ht.2.2.1], by simp [hud]⟩

private theorem near_three_wall (ha : 0 < a 0) (hy : a 0 < y 0) :
    ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), ∃ w : Ring.Wall,
      w.gap p.1 < 0 ∧ ∀ x ∈ [p.2] ++ [y,y], 0 < w.gap x := by
  obtain ⟨w, hx, hw⟩ := Cloud.isolated_left (x := 0) (U := [a]) (V := [y,y])
    (by simp [ha, ha.trans hy])
  have wa := hw a (by simp)
  have wy := hw y (by simp)
  filter_upwards [((w.gap_continuous.comp continuous_fst).tendsto ((0 : Point 2),a)).eventually_lt_const hx,
    ((w.gap_continuous.comp continuous_snd).tendsto ((0 : Point 2),a)).eventually_const_lt wa]
    with p hp hq
  exact ⟨w, hp, by simp [show 0 < w.gap p.2 from hq, wy]⟩

theorem moving_three (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {a y : Point 2}
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    Tendsto (fun p : Point 2 × Point 2 => joint ν z [0,0,p.2] [p.1,y,y] / powerKernel Δ 0 p.1 -
      joint ν z [0,a] [y,y] * leg ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  have hy' : y ≠ 0 := fun e => (ha.trans hy).ne' (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  obtain ⟨B, hb, hB, had⟩ := near_three_admits ha' hy' hne
  have hf := moving h hg hu hc (a := a) (X := fun x => [x]) (Y := fun _ => [y,y])
    hb (d := 5) (by decide) hB had (near_three_wall ha hy)
    (response_three_continuous h hg hu hc ha hy hb)
  have ht := (hf.const_mul (8 * factor Δ B ^ 2)).sub (moving_lower_charge h hg hu hc hne hy')
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hne)] with p hp
  rw [packet, mul_sub, ← mul_div_assoc, ← mul_assoc (8 * factor Δ B ^ 2),
    response_three h.toRegular hg hp hb, response_three h.toRegular hg hne hb]
  simp only [List.cons_append, List.nil_append, Cloud.joint_pair h hg hu hy'.symm, leg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
