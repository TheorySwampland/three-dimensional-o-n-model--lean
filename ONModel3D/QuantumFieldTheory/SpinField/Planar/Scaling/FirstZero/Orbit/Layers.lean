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
open Lower (mix mix_nonneg wall image direct direct_cross outerEdge)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c : ℝ} {q : Cycle} {d i : ℕ}

theorem slope_highest (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    q.slope ν z Δ = 2 * (1 - (d : ℝ)⁻¹) := by
  unfold Cycle.slope
  apply Tendsto.limUnder_eq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := Metric.tendsto_nhds.mp (Leg.highest h hd hk) _ (half_pos hε)
  simp only [Real.dist_eq] at ht ⊢
  exact (ref_close h ht).mono fun _ hp => hp.trans_lt (half_lt_self hε)

theorem zero (h : Selected ν S z μ Δ q)
    (hp : 0 < c) : Lowers q ν z Δ c 0 0 := by
  have h0 := (mix_edges h hp).direct false false
  refine h0.congr fun p => ?_
  simp only [mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero]
  rfl

theorem first (h : Selected ν S z μ Δ q)
    (hp : 0 < c) : Lowers q ν z Δ c 1 1 := by
  have he := mix_edges h hp
  have ht := (he.first.sub ((mix_unit h).const_mul (2*(1:ℝ)))).add
    (tendsto_const_nhds (x := (1:ℝ)^2 * 1))
  norm_num at ht
  refine ht.congr fun p => ?_
  have hv : entry (direct ν z c p.2 (mix Δ p.1 p.2)) 0 0 0 0 = 1 :=
    congrArg Complex.re ((Descent.surface h.free z p.2.2 0 ((wall c).height p.2.2)
      (Cloud.cube_prob (n := p.2.2) (x := 0) (r := p.2.1)).1 (mix_nonneg Δ p.1 p.2)).direct.vacuum)
  simp only [Nat.sub_self, hv,one_pow,mul_one]
  rfl

theorem second (h : Selected ν S z μ Δ q)
    (hp : 0 < c) :
    Lowers q ν z Δ c 2 (q.slope ν z Δ) := by
  have hh := (mix_edges h hp).direct true true
  have ht := ((cross_mix h hp).sub
    ((single_mix h hp).const_mul (2*q.slope ν z Δ))).add
    (hh.const_mul (q.slope ν z Δ ^ 2))
  rw [show powerKernel Δ 0 (image c) * q.slope ν z Δ * q.slope ν z Δ -
    2*q.slope ν z Δ * (powerKernel Δ 0 (image c) * q.slope ν z Δ) + q.slope ν z Δ ^ 2 *
      outerEdge (powerKernel Δ 0 (image c)) true true = 0 from by simp [outerEdge]; ring] at ht
  refine ht.congr fun p => ?_
  simp only [direct_cross h.toRegular]
  rfl

theorem highest (h : Selected ν S z μ Δ q)
    (hp : 0 < c)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) (hi : i ≤ d) : Lowers q ν z Δ c i (rate d i) := by
  cases i with
  | zero => rw [Descent.rate_zero]; exact zero h hp
  | succ j =>
    have h2 := contact_mix h
    rw [slope_highest h hd hk] at h2
    exact (mix_edges h hp).square hd.pos
      (fun p n hj => mix_cap h hp p n (hd.zero _ hj)) h2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
