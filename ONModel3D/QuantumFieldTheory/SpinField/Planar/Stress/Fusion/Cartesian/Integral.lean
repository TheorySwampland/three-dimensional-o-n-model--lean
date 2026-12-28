module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Basis

/-!
# Evaluating the mixed orientations

Internal conjugation symmetry reverses all charges without changing
the real expectation. The sign of the central spin can therefore be
fixed to positive while its coefficient and exterior assignment vary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open scoped Topology ComplexConjugate


variable {n : ℕ} {ν : State}

theorem modes_integral (hν : IsFreeBoundaryState betaChi ν) (t : Bool) (P N : List Site) :
    (∫ σ, modes t P σ * modes (!t) N σ ∂ν.toMeasure) = ((siteMoment ν P N).re : ℂ) := by
  rw [← siteMoment_real hν]
  cases t
  · rw [siteMoment_symm hν]
    apply integral_congr_ae
    filter_upwards with σ
    rw [mul_comm]
    simp [modes, mode]
    simp only [map_list_prod, List.map_map, Function.comp_def]
  · apply integral_congr_ae
    filter_upwards with σ
    simp [modes, mode]
    simp only [map_list_prod, List.map_map, Function.comp_def]

theorem product_integral (hν : IsFreeBoundaryState betaChi ν) (t : Bool) (b : Fin n → Bool)
    (p : Site) (x : Fin n → Site) :
    (∫ σ, product t b p x σ ∂ν.toMeasure) =
      ((siteMoment ν (p :: group x b t) (group x b (!t))).re : ℂ) := by
  rw [← modes_integral hν t]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  rw [product, mode_product x b t, ← mul_assoc]
  rfl

private def triple (t : Bool) (b : Fin n → Bool) (p : Site) (x : Fin n → Site)
    (u v : Site) (σ : SpinConfiguration 2) : ℂ :=
  mode t (σ u) * mode (!t) (σ v) * product t b p x σ

private theorem triple_integral (hν : IsFreeBoundaryState betaChi ν) (t : Bool) (b : Fin n → Bool)
    (p : Site) (x : Fin n → Site) (u v : Site) :
    (∫ σ, triple t b p x u v σ ∂ν.toMeasure) =
      ((siteMoment ν (p :: u :: group x b t) (v :: group x b (!t))).re : ℂ) := by
  rw [← modes_integral hν t]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  rw [triple, product, mode_product x b t]
  simp only [modes, List.map_cons, List.prod_cons]
  ring

theorem pair_integral (hν : IsFreeBoundaryState betaChi ν) (t : Bool) (b : Fin n → Bool)
    (p : Site) (x : Fin n → Site) (u v : Site) :
    (∫ σ, (pairing (σ u) (σ v) : ℂ) * product t b p x σ ∂ν.toMeasure) =
      (((((siteMoment ν (p :: u :: group x b t) (v :: group x b (!t))).re +
        (siteMoment ν (p :: v :: group x b t) (u :: group x b (!t))).re) / 2 : ℝ)) : ℂ) := by
  have he (σ : SpinConfiguration 2) :
      (pairing (σ u) (σ v) : ℂ) * product t b p x σ =
        (triple t b p x u v σ + triple t b p x v u σ) / 2 := by
    rw [pairing_eq t]
    unfold triple
    ring
  have hint (i j : Site) : Integrable (triple t b p x i j) ν.toMeasure := by
    have hm (b : Bool) (i : Site) : Continuous (fun σ : SpinConfiguration 2 => mode b (σ i)) :=
      (continuous_mode b).comp (continuous_apply i)
    exact (((hm t i).mul (hm (!t) j)).mul
      (continuous_product t b p x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [he]
  rw [integral_div, integral_add (hint _ _) (hint _ _), triple_integral hν, triple_integral hν]
  push_cast
  rfl

theorem integral_expand (ν : State) (i : Fin 2) (l : Fin n → Fin 2) (p : Site)
    (x : Fin n → Site) {M : SpinConfiguration 2 → ℝ} (hM : Continuous M)
    {E : Bool → (Fin n → Bool) → ℝ}
    (hE : ∀ t b, (∫ σ, (M σ : ℂ) * product t b p x σ ∂ν.toMeasure) = ↑(E t b)) :
    (∫ σ, M σ * spinProduct i l p x σ ∂ν.toMeasure) =
      ∑ t, ∑ b, (weight i l t b).re * E t b := by
  let G (t : Bool) (b : Fin n → Bool) (σ : SpinConfiguration 2) :=
    weight i l t b * ((M σ : ℂ) * product t b p x σ)
  have hc (t b) : Continuous (G t b) :=
    ((Complex.continuous_ofReal.comp hM).mul (continuous_product t b p x)).const_mul _
  have hi (t b) : Integrable (G t b) ν.toMeasure :=
    (hc t b).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' (t) : Integrable (fun σ => ∑ b, G t b σ) ν.toMeasure :=
    (continuous_finsetSum _ fun b _ => hc t b).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      ((M σ * spinProduct i l p x σ : ℝ) : ℂ) = ∑ t, ∑ b, G t b σ := by
    rw [Complex.ofReal_mul, spinProduct_expand]
    simp only [Finset.mul_sum, G, mul_left_comm (M σ : ℂ)]
  rw [← Complex.ofReal_re (∫ σ, M σ * spinProduct i l p x σ ∂ν.toMeasure),
    ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun t _ => hi' t), Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi t b), Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (∫ σ, G t b σ ∂ν.toMeasure) = weight i l t b * (E t b : ℂ) by
    unfold G
    rw [integral_const_mul, hE]]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian
end
