module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Pair
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection

/-! Each row admits plane reflection for all its positive-time words.
The lattice sites are reflected after rounding, on the same heated state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n : ℕ} {y : Config 2 n} {Δ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open StatisticalMechanics.Stiffness.Isotropy (reflected_form continuous_reindex)
open Stress.Fixed.Construction.Mirror
  (frame position_reflect reflected_distinct frame_continuous)

def sites (a : Spacing) (u : PositiveWord 2 (Fin 2)) := Collision.cell a ∘ u.point

def centers (a : Spacing) (u v : PositiveWord 2 (Fin 2)) : Fin (u.length + v.length) → Site :=
  Fin.append (axisReflection 0 0 ∘ sites a u) (sites a v)

theorem centers_reflected (ha : Vanishing a) (u v : PositiveWord 2 (Fin 2)) :
    Tendsto (fun k => position (a k) ∘ centers (a k) u v) atTop
      (𝓝 (Fin.append (frame.mulVec ∘ u.point) v.point)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, centers, Fin.append_left, position_reflect]
    exact (frame_continuous.tendsto _).comp (tendsto_pi_nhds.mp (centers_limit ha u.point) i)
  | right i =>
    simp only [Function.comp_apply, centers, Fin.append_right]
    exact tendsto_pi_nhds.mp (centers_limit ha v.point) i

theorem sites_positive (ha : Vanishing a) (u : PositiveWord 2 (Fin 2)) :
    ∀ᶠ k in atTop, ∀ i, 0 < sites (a k) u i 0 := by
  refine eventually_all.mpr fun i => ?_
  have ht := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (centers_limit ha u.point) i) 0
  filter_upwards [ht.eventually_const_lt (u.positive i)] with k hk
  change 0 < (a k).val * (sites (a k) u i 0 : ℝ) at hk
  exact_mod_cast pos_of_mul_pos_right hk (a k).property.le

theorem read_reflect (l : Fin 2 ⊕ Tensor) (s : Spin 2) :
    read (transform frame l) s = read l s := by cases l <;> rfl

def pairing (β : Length.Band) (a : Spacing) (t : ℝ) (u v : PositiveWord 2 (Fin 2)) : ℝ :=
  ∫ σ, product t u.label (sites a u) (σ ∘ axisReflection 0 0) *
    product t v.label (sites a v) σ ∂(XY.freeState β).toMeasure

theorem pairing_limit (h : Reheat.Realization S b a z P) (hS : IsRawField S)
    (u v : PositiveWord 2 (Fin 2)) :
    Tendsto (fun k => pairing (b k) (a k) (Real.sqrt 2 * (z k).val) u v) atTop
      (𝓝 (reflectedPairing (magneticExtension (Reheat.componentKernel P)) u v)) := by
  apply (product_limit h hS (Fin.append (transform frame ∘ u.label) v.label)
    (reflected_distinct u v) (x := fun k => centers (a k) u v)
    (centers_reflected h.fine u v)).congr
  intro k
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  simp only [product,centers,Fin.prod_univ_add,Function.comp_apply,Fin.append_left,
    Fin.append_right,read_reflect,pow_add]
  ring

theorem pairing_nonneg (ha : Vanishing a) (b : ℕ → Length.Band) (t : ℕ → ℝ)
    (u : Fin n → PositiveWord 2 (Fin 2)) (c : Fin n → ℝ) :
    ∀ᶠ k in atTop, 0 ≤ ∑ i, ∑ j, c i * c j * pairing (b k) (a k) (t k) (u i) (u j) := by
  have hs := eventually_all.mpr fun i => sites_positive ha (u i)
  filter_upwards [hs] with k hk
  have h := reflected_form ((Length.input (b k)).reflected.axis 0 0) (continuous_reindex _)
    Finset.univ (fun i σ => c i * product (t k) (u i).label (sites (a k) (u i)) σ)
    (fun i => continuous_const.mul (continuous_product ..))
    (fun i => Finset.univ.image (sites (a k) (u i)))
    (fun i σ τ he => by
      refine congrArg (c i * ·) (congrArg ((t k) ^ (u i).length * ·)
        (Finset.prod_congr rfl fun j hj => ?_))
      exact congrArg (read ((u i).label j)) (he _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)))
    (fun i _ x hx => by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact mul_nonneg (by decide) (hk i j).le)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [pairing, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

theorem positive (h : Reheat.Realization S b a z P) (hS : IsRawField S) :
    (magneticExtension (Reheat.componentKernel P)).IsReflectionPositive := by
  intro n u c
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (pairing_limit h hS (u i) (u j)).const_mul (c i*c j)
  exact ge_of_tendsto ht (pairing_nonneg h.fine b (fun k => Real.sqrt 2 * (z k).val) u c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere
end
