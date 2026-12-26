module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average.Sample

/-! Average a uniform estimate for normalized spin moments over
independent windows. The two words can have different lengths.
The exact product of grid masses is kept even when a sample is empty. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt)
open Split.Translation (row row_continuous sample_exists)

variable {k l : ℕ} {S : LatticeFamily}

namespace Average

private theorem estimate_pair (ν : State) (q : ℝ) (u : Fin k → Site) (v : Fin l → Site)
    {b d c ε : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : |q ^ (k+l) * (siteMoment ν (List.ofFn u) (List.ofFn v)).re - c| ≤ ε) :
    |(∫ σ, ((b : ℂ) * row q u σ) * starRingEnd ℂ ((d : ℂ) * row q v σ)
      ∂ν.toMeasure).re - c * (b * d)| ≤ ε * (b * d) := by
  have he : (∫ σ, ((b : ℂ) * row q u σ) * starRingEnd ℂ ((d : ℂ) * row q v σ)
      ∂ν.toMeasure) = ((b * d * q ^ (k+l) : ℝ) : ℂ) *
        siteMoment ν (List.ofFn u) (List.ofFn v) := by
    rw [siteMoment, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [row, List.map_ofFn, List.prod_ofFn, Function.comp_apply, map_mul, map_pow,
      Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    ac_rfl
  have hn := mul_nonneg hb hd
  rw [he, Complex.re_ofReal_mul, mul_assoc (b * d), mul_comm (b * d), ← sub_mul,
    abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right h hn

private theorem estimate (ν : State) (q : ℝ) {I J : Type} [Fintype I] [Fintype J]
    (b : I → ℝ) (d : J → ℝ) (u : I → Fin k → Site) (v : J → Fin l → Site)
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ j, 0 ≤ d j) {c ε : ℝ}
    (h : ∀ i j, |q ^ (k+l) * (siteMoment ν (List.ofFn (u i)) (List.ofFn (v j))).re - c| ≤ ε) :
    |(∫ σ, (∑ i, (b i : ℂ) * row q (u i) σ) *
      starRingEnd ℂ (∑ j, (d j : ℂ) * row q (v j) σ) ∂ν.toMeasure).re -
        c * ((∑ i, b i) * ∑ j, d j)| ≤ ε * ((∑ i, b i) * ∑ j, d j) := by
  have hi (i j) : Integrable (fun σ => ((b i : ℂ) * row q (u i) σ) *
      starRingEnd ℂ ((d j : ℂ) * row q (v j) σ)) ν.toMeasure :=
    ((continuous_const.mul (row_continuous q (u i))).mul (Complex.continuous_conj.comp
      (continuous_const.mul (row_continuous q (v j))))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Complex.re_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j), Complex.re_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    estimate_pair ν q (u i) (v j) (hb i) (hd j) (h i j))

end Average

open Average

theorem average (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    {f : Fin k → RealTest} {g : Fin l → RealTest} {x : Fin k → Point 2} {y : Fin l → Point 2}
    {δ : ℝ} (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) (hg : ∀ i, IsUnitBumpAt (g i) (y i) δ)
    {c ε : ℝ} (h : ∀ u : Fin k → Site, ∀ v : Fin l → Site,
      (∀ i, dist (latticePoint a.val (u i)) (x i) ≤ δ) →
      (∀ i, dist (latticePoint a.val (v i)) (y i) ≤ δ) →
      |(z a).val ^ (k+l) * (siteMoment ν (List.ofFn u) (List.ofFn v)).re - c| ≤ ε) :
    |(moment (law ν S z a) (List.ofFn f) (List.ofFn g)).re -
        c * ((∏ i, gridMass a (f i)) * ∏ i, gridMass a (g i))| ≤
      ε * ((∏ i, gridMass a (f i)) * ∏ i, gridMass a (g i)) := by
  choose s hs hu using fun i => sample_exists a (hf i)
  choose t ht hv using fun i => sample_exists a (hg i)
  rw [moment, law, ProbabilityMeasure.toMeasure_map, integral_map
    (lattice_scaled hS z _).1.aemeasurable (continuous_word _ _).aestronglyMeasurable,
    ← score_sum hs, ← score_sum ht]
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  simp_rw [magnetic_product hS z hs, magnetic_product hS z ht]
  refine estimate ν (z a).val (score a f) (score a g) (sites (s := s)) (sites (s := t))
    (score_nonneg hf) (score_nonneg hg) ?_
  exact fun u v => h (sites u) (sites v) (fun i => hu i (u i)) (fun i => hv i (v i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
