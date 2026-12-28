module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Average

/-! # Off-diagonal point convergence along the given weak limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : FieldLaw 1}
  {s q : ℕ → ℕ} {G : Point 2 → ℝ}

/-- Normalized two-bump readings converge to the smoothed covariance. -/
theorem normalized {f g : RealTest} {z : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q P) :
    Tendsto (fun n =>
      (∫ σ, Law.reading ν (s n) (q n) f σ * Law.reading ν (s n) (q n) g σ ∂ν.toMeasure) /
        (mass (q n) f * mass (q n) g)) atTop (𝓝 (fieldPair P unit f g)) := by
  have hm := ((mass_limit hf).mul (mass_limit hg)).comp hq
  rw [one_mul] at hm
  have he := (hl.pair f g hf.hasCompactSupport hg.hasCompactSupport).div hm one_ne_zero
  rw [div_one] at he
  exact he

private theorem close {u v a ε : ℝ} (hp : 0 < v)
    (h : |u - v * a| ≤ v * ε) : dist a (u / v) ≤ ε := by
  have he : u / v - a = (u - v * a) / v := by field_simp
  rw [dist_comm, Real.dist_eq, he, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (h.trans_eq (mul_comm _ _))

theorem Regular.moving (h : Regular P unit G)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q P)
    {i : ℕ → Site} {z : Point 2} (hz : z ≠ 0)
    (hi : Tendsto (fun n => Law.point (q n) (i n)) atTop (𝓝 z)) :
    Tendsto (fun n => (q n : ℝ) * D ν (s n) (i n)) atTop (𝓝 (G z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hu⟩ := uniform hν ht hs hq hz hi he
  have hr : Tendsto (fun n => 2 * bumpScale n) atTop (𝓝 0) := by
    simpa only [mul_zero] using bumpScale_limit.const_mul 2
  obtain ⟨k,hk,hc⟩ := ((hr.eventually_le_const hδ).and
    (Metric.tendsto_nhds.mp (h.limit z hz) _ he)).exists
  let f := cubicBump (bumpScale k) (bumpScale_pos k)
  let g := shiftProbe z f
  have hf : IsUnitBumpAt f 0 (bumpScale k) := isUnitBumpAt_cubicBump _ _
  have hg : IsUnitBumpAt g z (bumpScale k) := by
    simpa only [zero_add] using hf.shift z
  have hm := ((mass_limit hf).mul (mass_limit hg)).comp hq
  rw [one_mul] at hm
  have hw := normalized hf hg hq hl
  filter_upwards [hq.eventually_ge_atTop 1, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp hw _ he, hu] with n hn hp hv hnear
  have ha := close hp (average hf hg hν (s n) hn
    (fun j hj => hnear j (hj.trans hk)))
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ha ((dist_triangle _ _ _).trans_lt
      (add_lt_add hv hc))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
