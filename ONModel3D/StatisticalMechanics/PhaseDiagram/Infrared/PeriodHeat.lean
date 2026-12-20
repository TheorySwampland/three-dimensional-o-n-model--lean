module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Heat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Multiplier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period

/-! Periodization intertwines the lattice walk and the torus walk. For each
fixed truncation, sufficiently large tori give exactly its lattice energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter StatMech.FrontierA

variable {N : ℕ+}

theorem periodFields_laplace (k : ℕ) (f : Source N) (j : Fin N) :
    periodFields k (laplace f) j = torusLaplace (periodFields k f j) := by
  funext y
  let π : SpinSpace N →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
  change π (periodize k (laplace f) y) = _
  rw [periodize_laplace, map_sum]
  simp only [map_add, map_sub]
  rfl

theorem periodFields_heat (k : ℕ) (f : Source N) (j : Fin N) :
    periodFields k (heat f) j = torusWalk (periodFields k f j) := by
  funext y
  rw [heat_apply, torusWalk, ← periodFields_laplace, div_eq_mul_inv, mul_comm _ (12 : ℝ)⁻¹]
  simp only [periodFields, periodize, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
    Finsupp.sub_apply, Finsupp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

theorem periodFields_heat_pow (k n : ℕ) (f : Source N) (j : Fin N) :
    periodFields k ((heat ^ n) f) j = torusWalk^[n] (periodFields k f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, periodFields_heat, ih, Function.iterate_succ_apply']

theorem periodFields_potential (k n : ℕ) (f : Source N) (j : Fin N) :
    periodFields k (potential n f) j = torusPotential n (periodFields k f j) := by
  funext y
  let π : SpinSpace N →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
  change π (periodize k (potential n f) y) = _
  rw [torusPotential, div_eq_mul_inv, mul_comm _ (12 : ℝ)⁻¹]
  simp only [← periodFields_heat_pow, potential, periodize, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_finsetSum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    map_smul, map_sum, smul_eq_mul]
  rfl

theorem eventually_cost_potential_eq (n : ℕ) (f : Source N) :
    ∀ᶠ k in atTop, cost (potential n f) =
      ∑ j, isingTorusDirichlet (torusPotential n (periodFields k f j)) := by
  filter_upwards [eventually_injOn_dyadic
    ((potential n f).support ∪ (laplace (potential n f)).support)] with k hk
  rw [← period_energy_eq_cost_of_injOn _ hk, Periodic.energy]
  simp only [periodFields_potential]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
