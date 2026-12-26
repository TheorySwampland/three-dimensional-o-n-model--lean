module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Moving.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! Jointly varying the inner and exterior positions still permits a
single ball for the projection. The one-leg coefficient is frozen at
the limiting exterior configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Pole (Admits tip)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}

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

theorem moving (h : Sample ν S z μ Δ U)
    {a : Point 2} {X Y : Point 2 → List (Point 2)} {H B : ℝ} {d : ℕ}
    (hH : 0 < H) (hd : 4 ≤ d) (hh : H ≤ 1/2)
    (ha : ∀ᶠ u in 𝓝 a, Admits H B d (X u) (Y u))
    (hw : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), ∃ w : Ring.Wall,
      w.gap p.1 < 0 ∧ ∀ x ∈ X p.2 ++ Y p.2, 0 < w.gap x)
    (hc₀ : ContinuousAt (fun p : Point 2 × Point 2 =>
      response U ν z Δ B [p.1] [] (X p.2) (Y p.2)) (0,a)) :
    Tendsto (fun p : Point 2 × Point 2 => packet U ν z Δ B (X p.2) (Y p.2) p.1 -
      response U ν z Δ B [0] [] (X a) (Y a) * leg U ν z Δ tip p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ht := moving_at h.general (by norm_num : (0:ℝ) < 16) hH hd hh ha hw hc₀
  rw [approach_power h.toRegular] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
