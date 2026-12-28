module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Shortfall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Limit
import Mathlib.Tactic.Linarith

/-! From fixed-arm comparison with logarithmic shoulder costs
to vanishing of the negative part of the radial error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Radial

/-- Compare a fixed arm to a sufficiently small angular band. The
single-shoulder allowance need only have logarithmic partial sums.
The late threshold may depend on the arm and the band separately. -/
structure Lower {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {δ : FieldLaw 2 → ℝ} (T : Secant ν S p δ)
    (G : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop where
  order : ∀ j k : ℕ, j ≤ k → ∀ u, G j u ≤ G k u
  arm : ∀ n a, ∀ᶠ i in atTop, IntegrableOn (T.row t n i) (band a)
  radial : ∀ k i a, IntegrableOn (fun s => G k (t i + s)) (band a)
  cost : ∀ a, ∃ (u : ℕ → ℕ → ℝ) (err : ℕ → ℝ), LogCost u ∧ Tendsto err atTop (𝓝 0) ∧
    ∀ n, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      shortfall a (T.row t n i) (fun s => G j (t i + s)) ≤ err j + 4 * u j i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {T : Secant ν S p δ} {G : ℕ → ℝ → ℝ}

/-- Select a cheap band at the actual mesh, then compare it to any
later angular band. The selected index may vary with the mesh. -/
theorem Lower.fixed (h : Lower T G t) (n a : ℕ) :
    Tendsto (fun z : ℕ × ℕ => shortfall a (T.row t n z.2)
      (fun s => G z.1 (t z.2 + s))) angles (𝓝 0) := by
  obtain ⟨u, err, hu, he, hc⟩ := h.cost a
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hc n).and (he.eventually_lt_const (half_pos hε)))
  obtain ⟨m, hm⟩ := hu.choose N (show 0 < ε / 8 by linarith only [hε])
  have hlate := (eventually_all_finset (Finset.Ico N m)).mpr
    (fun j hj => (hN j (Finset.mem_Ico.mp hj).1).1)
  filter_upwards [eventually_ge_atTop m] with k hk
  filter_upwards [hm, hlate, h.arm n a] with i hi hl ha
  obtain ⟨j, hj, hj'⟩ := hi
  obtain ⟨hjN,hjm⟩ := Finset.mem_Ico.mp hj
  have hle := mono ha (h.radial k i a) ha (h.radial j i a)
    (fun _ _ => le_rfl) (fun _ _ => h.order j k (hjm.le.trans hk) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg _ _ _)]
  exact hle.trans_lt (by linarith only [hl j hj, hj', (hN j hjN).2])

/-- Control the entire negative part, first choosing a fixed arm
and only afterwards choosing the angles and mesh thresholds. -/
theorem Lower.vanish (h : Lower T G t) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hT : T.Budget)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (a : ℕ) :
    Tendsto (fun z : ℕ × ℕ => shortfall a (fun s => δ (Orbit.timeAct p s P))
      (fun s => G z.1 (t z.2 + s))) angles (𝓝 0) := by
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, hv, hl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  have he : 0 < ε / 3 := by linarith only [hε]
  obtain ⟨n, hn⟩ := ((T.limit_mass hν hS hp hT hP a).eventually_lt_const he).exists
  have hf := T.orbit_integrable hν hS hp hT hP a
  have h₁ := T.limit_integrable hν hS hp hP n a
  have h₂ := (T.row_mass hν hS hp ht hl n a (h.arm n a)).eventually_lt_const he
  filter_upwards [eventually_curry_iff.mp ((h.fixed n a).eventually_lt_const he)] with k hk
  filter_upwards [hk, h₂, h.arm n a] with i hi hi' hi''
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg _ _ _)]
  exact (via hf (h.radial k i a) h₁ hi'').trans_lt
    (by linarith only [hn, hi, hi'])

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
