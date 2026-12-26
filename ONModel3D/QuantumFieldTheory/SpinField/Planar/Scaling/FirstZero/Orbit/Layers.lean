module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Limit

/-! The same radial average works at both endpoints. A highest charge,
if present, fixes its slope by the comparison along the outward return. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Descent (entry rate)
open Lower (mixAt wall image direct direct_cross_at outerEdge)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c : ℝ} {q : Cycle} {d i : ℕ}

variable {Γ : Ring.Gauge}

theorem slope_highest_at (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    q.slopeAt ν z Γ = 2 * (1 - (d : ℝ)⁻¹) := by
  unfold Cycle.slopeAt
  apply Tendsto.limUnder_eq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hc⟩ := covers h
  have ht := Metric.tendsto_nhds.mp (Leg.highest_at h hK hd hk) _ (half_pos hε)
  simp only [Real.dist_eq] at ht ⊢
  exact (ref_close_at h hc ht).mono fun _ hp => hp.trans_lt (half_lt_self hε)

theorem zero_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) : LowersAt q ν z Γ c 0 0 := by
  have h0 := (mix_edges_at h hp).direct false false
  refine h0.congr fun p => ?_
  simp only [mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero]
  rfl

theorem first_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) : LowersAt q ν z Γ c 1 1 := by
  have he := mix_edges_at h hp
  have ht := (he.first.sub ((mix_unit_at h).const_mul (2*(1:ℝ)))).add
    (tendsto_const_nhds (x := (1:ℝ)^2 * 1))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [(mix_thin_at q h.control).pos] with p hp'
  have hv : entry (direct ν z c p.2 (mixAt Γ p.1 p.2)) 0 0 0 0 = 1 :=
    congrArg Complex.re ((Descent.surface h.free z p.2.2 0 ((wall c).height p.2.2)
      (Cloud.cube_prob (n := p.2.2) (x := 0) (r := p.2.1)).1 hp').direct.vacuum)
  simp only [Nat.sub_self, hv,one_pow,mul_one]
  rfl

theorem second_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) :
    LowersAt q ν z Γ c 2 (q.slopeAt ν z Γ) := by
  have hh := (mix_edges_at h hp).direct true true
  have ht := ((cross_mix_at h hp).sub
    ((single_mix_at h hp).const_mul (2*q.slopeAt ν z Γ))).add
    (hh.const_mul (q.slopeAt ν z Γ ^ 2))
  rw [show Γ.kernel 0 (image c) * q.slopeAt ν z Γ * q.slopeAt ν z Γ -
    2*q.slopeAt ν z Γ * (Γ.kernel 0 (image c) * q.slopeAt ν z Γ) + q.slopeAt ν z Γ ^ 2 *
      outerEdge (Γ.kernel 0 (image c)) true true = 0 from by simp [outerEdge]; ring] at ht
  refine ht.congr fun p => ?_
  simp only [direct_cross_at]
  rfl

theorem highest_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) (hi : i ≤ d) : LowersAt q ν z Γ c i (rate d i) := by
  cases i with
  | zero => rw [Descent.rate_zero]; exact zero_at h hp
  | succ j =>
    have h2 := contact_mix_at h
    rw [slope_highest_at h hd hk] at h2
    exact (mix_edges_at h hp).square hd.pos
      (fun p n hj => mix_cap_at h hp p n (hd.zero _ hj)) h2 hi

theorem lowers_power (q : Cycle) (ν : State) (z : UnitFn) (Δ c : ℝ) (i : ℕ) (m : ℝ) :
    LowersAt q ν z (Ring.homogeneous Δ) c i m = Lowers q ν z Δ c i m := by
  simp only [LowersAt, Lowers, mix_power]

theorem slope_highest (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    q.slope ν z Δ = 2 * (1 - (d : ℝ)⁻¹) := by
  simpa only [slope_power] using slope_highest_at h.general hd hk

theorem zero (h : Selected ν S z μ Δ q)
    (hp : 0 < c) : Lowers q ν z Δ c 0 0 := by
  simpa only [lowers_power] using zero_at h.general hp

theorem first (h : Selected ν S z μ Δ q)
    (hp : 0 < c) : Lowers q ν z Δ c 1 1 := by
  simpa only [lowers_power] using first_at h.general hp

theorem second (h : Selected ν S z μ Δ q)
    (hp : 0 < c) :
    Lowers q ν z Δ c 2 (q.slope ν z Δ) := by
  simpa only [lowers_power, slope_power] using second_at h.general hp

theorem highest (h : Selected ν S z μ Δ q)
    (hp : 0 < c)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) (hi : i ≤ d) : Lowers q ν z Δ c i (rate d i) := by
  simpa only [lowers_power] using highest_at h.general hp hd hk hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
