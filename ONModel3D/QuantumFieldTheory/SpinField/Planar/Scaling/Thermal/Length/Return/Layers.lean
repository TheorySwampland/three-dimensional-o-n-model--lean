module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Limit

/-! The returning sample determines the slope and the reflected square at every available degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle unitReading)
open Collision.Descent (rate)
open Collision.Lower (image direct_cross_at outerEdge)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {c : ℝ} {q : Cycle} {d i : ℕ}

variable {Γ : Ring.Gauge}

theorem slope_highest_at (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    slopeAt q ν z Γ = 2 * (1 - (d : ℝ)⁻¹) := by
  unfold slopeAt
  apply Tendsto.limUnder_eq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hc⟩ := covers h
  have ht := Metric.tendsto_nhds.mp (Leg.highest_at h hK hd hk) _ (half_pos hε)
  simp only [Real.dist_eq] at ht ⊢
  exact (ref_close_at h hc ht).mono fun _ hp => hp.trans_lt (half_lt_self hε)

theorem second_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) :
    LowersAt q ν z Γ c 2 (slopeAt q ν z Γ) := by
  have hh := (mix_edges_at h hp).direct true true
  have ht := ((cross_mix_at h hp).sub
    ((single_mix_at h hp).const_mul (2*slopeAt q ν z Γ))).add
    (hh.const_mul (slopeAt q ν z Γ ^ 2))
  rw [show Γ.kernel 0 (image c) * slopeAt q ν z Γ * slopeAt q ν z Γ -
    2*slopeAt q ν z Γ * (Γ.kernel 0 (image c) * slopeAt q ν z Γ) + slopeAt q ν z Γ ^ 2 *
      outerEdge (Γ.kernel 0 (image c)) true true = 0 from by simp [outerEdge]; ring] at ht
  refine ht.congr fun p => ?_
  simp only [direct_cross_at]
  rfl

theorem highest_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) (hi : i ≤ d) : LowersAt q ν z Γ c i (rate d i) := by
  cases i with
  | zero => rw [Collision.Descent.rate_zero]; exact zero_at h hp
  | succ j =>
    have h2 := contact_mix_at h
    rw [slope_highest_at h hd hk] at h2
    exact (mix_edges_at h hp).square hd.pos
      (fun p n hj => mix_cap_at h hp p n (hd.zero _ hj)) h2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
