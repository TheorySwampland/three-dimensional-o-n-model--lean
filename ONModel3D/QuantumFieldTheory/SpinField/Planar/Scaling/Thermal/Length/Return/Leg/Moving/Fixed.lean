module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Moving.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.One

/-! Uniform projection for a moving exterior and its one-point specialization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Pole (Admits tip)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail}

theorem moving_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    {a : Point 2} {X Y : Point 2 → List (Point 2)} {H B : ℝ} {d : ℕ}
    (hH : 0 < H) (hd : 4 ≤ d) (hh : H ≤ 1/2)
    (ha : ∀ᶠ u in 𝓝 a, Admits H B d (X u) (Y u))
    (hw : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), ∃ w : Ring.Wall,
      w.gap p.1 < 0 ∧ ∀ x ∈ X p.2 ++ Y p.2, 0 < w.gap x)
    (hc₀ : ContinuousAt (fun p : Point 2 × Point 2 =>
      responseAt U ν z Γ B [p.1] [] (X p.2) (Y p.2)) (0,a)) :
    Tendsto (fun p : Point 2 × Point 2 => packetAt U ν z Γ B (X p.2) (Y p.2) p.1 -
      responseAt U ν z Γ B [0] [] (X a) (Y a) * legAt U ν z Γ tip p.1)
      (approach Γ K ×ˢ 𝓝 a) (𝓝 0) := by
  let L := responseAt U ν z Γ B [0] [] (X a) (Y a)
  let R := max 1 |L|
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,hT⟩ := compare_at (unit_tip_at h) h hK hH hh hd
    (le_max_left 1 _ : 1 ≤ R) (half_pos hε)
  have he := hw.and (Metric.tendsto_nhds.mp hc₀.tendsto _ (half_pos ht))
  rw [nhds_prod_eq] at he
  obtain ⟨D,hD,V,hV,hDV⟩ := eventually_prod_iff.mp he
  obtain ⟨ζ,hζ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  have hball (x : Point 2) (hx : ‖x‖ ≤ ζ) : D x :=
    hsub (Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le hx))
  obtain ⟨ρ,hρ,hr⟩ := hT ζ hζ
  have hv : ∀ᶠ v : Point 2 in 𝓝[≠] 0, 0 < ‖v‖ ∧ ‖v‖ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds _ hρ)] with v hv hv'
    exact ⟨norm_pos_iff.mpr hv,(dist_zero_right v).symm.trans_le (Metric.mem_closedBall.mp hv')⟩
  filter_upwards [tendsto_fst.eventually (hv.filter_mono (approach_le Γ K)),
    tendsto_snd.eventually (ha.and hV), tendsto_fst.eventually (admissible Γ K)] with p hp hq hk
  have hs : SourceAt U ν z Γ H R ζ t B d (X p.2) (Y p.2) L := by
    refine source_of_ball_at hq.1 h (le_max_right ..) hζ ht
      (fun x hx => (hDV (hball x hx) hq.2).1) ?_
    intro x hx
    have hl := (hDV (hball x hx) hq.2).2
    rw [Real.dist_eq] at hl
    exact hl.le
  rw [Real.dist_eq,sub_zero]
  exact (hr hq.1 hs hp.1 hp.2 hk).trans_lt (half_lt_self hε)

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
