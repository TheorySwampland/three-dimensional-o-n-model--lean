module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.MultiplierBound
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Inverting the positive torus Laplacian on a mean-zero source,
continuity/quenched.md, line 65 and embedding/polynomial.md, lines 83–88.
Fourier inversion gives convergence of the images of the truncated
potentials. The range is closed on each finite torus. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter StatMech.FrontierA Infrared
open scoped Topology ComplexConjugate

variable {k : ℕ}

theorem frequencyCost_torusLaplace (g : DyadicTorus k → ℝ) :
    frequencyCost (torusLaplace g) = isingTorusDirichlet g := by
  rw [frequencyCost, dirichlet_nonzero]
  refine congrArg (· / (Fintype.card (DyadicTorus k) : ℝ)) (Finset.sum_congr rfl ?_)
  intro χ hχ
  have hp := isingTorusCharacterDispersion_pos_of_ne_zero χ (Finset.mem_erase.mp hχ).1
  rw [fourier_torusLaplace, Complex.normSq_mul, Complex.normSq_ofReal, div_eq_iff hp.ne']
  ring

private theorem tendsto_fourier_image (f : DyadicTorus k → ℝ) (hf : ∑ x, f x = 0)
    (χ : Periodic.Frequency k) :
    Tendsto (fun n => finiteTorusFourierCoeff (torusLaplace (torusPotential n f)) χ)
      atTop (𝓝 (finiteTorusFourierCoeff f χ)) := by
  simp_rw [fourier_torusLaplace, dispersion_mul_fourier_torusPotential]
  by_cases hχ : χ = 0
  · subst χ
    have hz : finiteTorusFourierCoeff f (0 : Periodic.Frequency k) = 0 := by
      simp only [finiteTorusFourierCoeff, AddChar.zero_apply, mul_one, ← Complex.ofReal_sum,
        hf, Complex.ofReal_zero]
    simp only [hz, mul_zero]
    exact tendsto_const_nhds
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ hχ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (torusWalk_multiplier_mem χ).1
    (sub_lt_self _ (by positivity))
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
  simpa only [Function.comp_def, sub_zero, Complex.ofReal_one, one_mul] using
    hc.mul_const (finiteTorusFourierCoeff f χ)

theorem tendsto_torusLaplace_torusPotential (f : DyadicTorus k → ℝ) (hf : ∑ x, f x = 0) :
    Tendsto (fun n => torusLaplace (torusPotential n f)) atTop (𝓝 f) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  have hc : Tendsto (fun n => (torusLaplace (torusPotential n f) x : ℂ))
      atTop (𝓝 (f x : ℂ)) := by
    simp_rw [finiteTorus_fourier_inversion _ x]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun χ _ => ?_)
    exact (tendsto_fourier_image f hf χ).mul_const (conj (χ x))
  exact Complex.continuous_re.continuousAt.tendsto.comp hc

theorem exists_potential (f : DyadicTorus k → ℝ) (hf : ∑ x, f x = 0) :
    ∃ g : DyadicTorus k → ℝ, torusLaplace g = f ∧ isingTorusDirichlet g = frequencyCost f := by
  let L : (DyadicTorus k → ℝ) →ₗ[ℝ] (DyadicTorus k → ℝ) :=
    { toFun := torusLaplace
      map_add' := by
        intro u v
        funext x
        simp only [torusLaplace, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      map_smul' := by
        intro c u
        funext x
        simp only [torusLaplace, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
          mul_add, mul_sub] }
  have hm : f ∈ LinearMap.range L := (LinearMap.range L).isClosed_of_finiteDimensional.mem_of_tendsto
    (tendsto_torusLaplace_torusPotential f hf) (Eventually.of_forall fun n => ⟨torusPotential n f, rfl⟩)
  obtain ⟨g,hg⟩ := hm
  change torusLaplace g = f at hg
  exact ⟨g, hg, (frequencyCost_torusLaplace g).symm.trans (congrArg frequencyCost hg)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
