module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Inner

/-! The two distinct coefficients hold on one and the same trajectory.
For each fixed multiple of the arm length the inner limits come first.
Only after those limits do we send the multiple to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Equator.Law (dimension)
open Equator.Rigid.Special.Radial (primary_system)
open Dose.Recovery (candidate)
open NonGaussian (betaChi)
open Filter
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {ρ τ : ℝ}

theorem trajectory (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hτ : 0 < τ) (hτ' : τ ≤ 95/32) (T : Assembly.Trajectory ν hS f ρ τ)
    (hi : Determinant.Initial betaChi T.s (fun i => Orbit.window ν hS f (T.pos i))) :
    ∃ c₀ c₁ : ℝ, c₁ < c₀ ∧ ∀ (j : Fin 3) (b : Bool) (k : Fin 2),
      Tendsto (fun q : ℕ × (ℕ × ℕ) =>
        Projection.D ν (Pairing.innerArm ν T.s T.n (fun i => Orbit.window ν hS f (T.pos i))
          T.k j b (if b then c₁ else c₀) k q.2)
          ((q.1 * Pairing.spacing T.s T.n T.k q.2 : ℕ):ℝ) /
        Direction.weight ν b (Pairing.spacing T.s T.n T.k q.2)
          (q.1 * Pairing.spacing T.s T.n T.k q.2))
        (atTop.curry (atTop.curry atTop)) (𝓝 0) := by
  let Δ := dimension f T.inner
  let d := candidate f T.inner
  let g := (primary_system hν hS hf T.primary).geometry
  let c := initialCoefficient g d
  have hΔ : 0 < Δ := lt_trans (by norm_num) (Primary.row hν hS hf T.primary).2.2.1
  have hd : 0 < d := one_pos.trans_le (Primary.standard hν hS hf T.primary).1
  have hc : 0 < c := initial_pos hν hS hf T.primary g
  refine ⟨coefficient Δ d c false,coefficient Δ d c true,coefficient_lt hΔ hd hc,?_⟩
  intro j b k
  have he : (if b then coefficient Δ d c true else coefficient Δ d c false) =
      coefficient Δ d c b := by cases b <;> rfl
  simp only [he]
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  have hz := rate_primary hν hS hf T.primary g j b
  filter_upwards [eventually_ge_atTop 128,Metric.tendsto_nhds.mp hz _ (half_pos hε)]
    with n hn hn'
  have hw := inner_fixed hν hS hf hτ hτ' T hi g j b k c hn
  filter_upwards [Metric.tendsto_nhds.mp hw _ (half_pos hε)] with q hq
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hq hn').trans_eq (add_halves ε))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
