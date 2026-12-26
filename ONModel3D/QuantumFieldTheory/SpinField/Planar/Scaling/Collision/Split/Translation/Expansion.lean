module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation.Weight

/-! The two repeated probes give two independent sums over ordered
tuples. The same formula covers arbitrary coincidences and k = 0. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint shiftProbe)

variable {S : LatticeFamily} {k : ℕ} {s t : Finset Site} {a : Spacing} {f g : RealTest}

private theorem row_pair (ν : State) (b c q : ℝ) (u v : Fin k → Site) :
    (∫ σ, ((b : ℂ) * row q u σ) * starRingEnd ℂ ((c : ℂ) * row q v σ)
      ∂ν.toMeasure).re = b * c * sites ν q u v := by
  have he : (∫ σ, ((b : ℂ) * row q u σ) * starRingEnd ℂ ((c : ℂ) * row q v σ)
      ∂ν.toMeasure) = ((b * c * q ^ (k + k) : ℝ) : ℂ) *
        siteMoment ν (List.ofFn u) (List.ofFn v) := by
    rw [siteMoment, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [row, List.map_ofFn, List.prod_ofFn, Function.comp_apply, map_mul, map_pow,
      Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    ring
  rw [he, Complex.re_ofReal_mul, sites, mul_assoc (b * c)]

private theorem finite_rows (ν : State) (q : ℝ) {I J : Type} [Fintype I] [Fintype J]
    (b : I → ℝ) (c : J → ℝ) (u : I → Fin k → Site) (v : J → Fin k → Site) :
    (∫ σ, (∑ i, (b i : ℂ) * row q (u i) σ) *
      starRingEnd ℂ (∑ j, (c j : ℂ) * row q (v j) σ) ∂ν.toMeasure).re =
      ∑ i, ∑ j, b i * c j * sites ν q (u i) (v j) := by
  have h (i j) : Integrable (fun σ => ((b i : ℂ) * row q (u i) σ) *
      starRingEnd ℂ ((c j : ℂ) * row q (v j) σ)) ν.toMeasure :=
    ((continuous_const.mul (row_continuous q (u i))).mul (Complex.continuous_conj.comp
      (continuous_const.mul (row_continuous q (v j))))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j)),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j), Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => row_pair ν _ _ _ _ _

private theorem repeated_integral (ν : State) (hS : IsRawField S) (z : UnitFn)
    (a : Spacing) (k : ℕ) (f g : RealTest) :
    repeated (law ν S z a) k f g =
      (∫ σ, magnetic ((z a).val • S a σ) f ^ k *
        starRingEnd ℂ (magnetic ((z a).val • S a σ) g ^ k) ∂ν.toMeasure).re := by
  rw [repeated, moment, law, ProbabilityMeasure.toMeasure_map, integral_map
    (lattice_scaled hS z _).1.aemeasurable (continuous_word _ _).aestronglyMeasurable]
  simp only [List.map_replicate, List.prod_replicate]

theorem shifted (ν : State) (hS : IsRawField S) (z : UnitFn)
    (hs : Sample a f s) (ht : Sample a g t) (w : Site) (k : ℕ) :
    repeated (law ν S z a) k (shiftProbe (latticePoint a.val w) f) g =
      ∑ u : Fin k → ↥s, ∑ v : Fin k → ↥t, weight a f u * weight a g v *
        sites ν (z a).val (fun i => w + (u i).val) (fun i => (v i).val) := by
  rw [repeated_integral ν hS]
  simp_rw [magnetic_power hS z hs, magnetic_power_base hS z ht]
  exact finite_rows ν (z a).val (weight a f) (weight a g)
    (fun u i => w + (u i).val) (fun v i => (v i).val)

theorem unshifted (ν : State) (hS : IsRawField S) (z : UnitFn)
    (hs : Sample a f s) (ht : Sample a g t) (k : ℕ) :
    repeated (law ν S z a) k f g =
      ∑ u : Fin k → ↥s, ∑ v : Fin k → ↥t, weight a f u * weight a g v *
        sites ν (z a).val (fun i => (u i).val) (fun i => (v i).val) := by
  rw [repeated_integral ν hS]
  simp_rw [magnetic_power_base hS z hs, magnetic_power_base hS z ht]
  exact finite_rows ν (z a).val (weight a f) (weight a g)
    (fun u i => (u i).val) (fun v i => (v i).val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation
