module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Product
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection

/-! # Reflection positivity before taking the mesh limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

open StatisticalMechanics.Stiffness.Isotropy (reflected_form continuous_reindex)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration)

/-- The reflected and unreflected parts are evaluated in the same configuration. -/
def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (k : ℕ) (u v : PositiveWord 2 (Fin 2)) : ℝ :=
  ∫ σ, product Δ B z D k u (σ ∘ axisReflection 0 0) * product Δ B z D k v σ ∂ν.toMeasure

theorem pairing_nonneg (hν : IsFreeBoundaryState betaChi ν) {n : ℕ}
    (u : Fin n → PositiveWord 2 (Fin 2)) (c : Fin n → ℝ) :
    ∀ᶠ k in atTop, 0 ≤ ∑ i, ∑ j, c i * c j * pairing ν Δ B z D k (u i) (u j) := by
  have hs := eventually_all.mpr fun i => sites_positive D (u i)
  filter_upwards [hs] with k hk
  have h := reflected_form ((Threshold.reflected hν).1.axis 0 0) (continuous_reindex _)
    Finset.univ (fun i σ => c i * product Δ B z D k (u i) σ)
    (fun i => continuous_const.mul (continuous_product Δ B z D k (u i)))
    (fun i => sites D k (u i))
    (fun i σ τ he => congrArg (c i * ·) (product_local Δ B z D k (u i) he))
    (fun i _ x hx => by
      change 0 ≤ 2 * x 0
      exact mul_nonneg (by decide) (hk i x hx).le)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [pairing, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

/-- Integer sites for the cross-pairing. Rounding is performed before
reflection. This does not require a reflection-equivariant cell convention. -/
def centers (k : ℕ) (u v : PositiveWord 2 (Fin 2)) : Fin (u.length + v.length) → Site :=
  Fin.append (fun i => axisReflection 0 0 (meshSite k (u.point i))) (meshSite k ∘ v.point)

/-- The reflected word is an ordinary lattice word with transformed positions
and tensor labels. -/
theorem pairing_eq_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ)
    (u v : PositiveWord 2 (Fin 2)) :
    pairing ν Δ B z D k u v =
      word ν Δ B z D (integerMesh k) k
        (referenceSlot ∘ Fin.append (transform frame ∘ u.label) v.label) (centers k u v) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  simp only [product, centers, Fin.prod_univ_add, Function.comp_apply, Fin.append_left,
    Fin.append_right, translate_reflect, reading_reflect]

theorem reflected_distinct (u v : PositiveWord 2 (Fin 2)) :
    Function.Injective (Fin.append (frame.mulVec ∘ u.point) v.point) := by
  refine Fin.append_injective_iff.mpr
    ⟨frame_injective.comp u.distinct, v.distinct, fun i j he => ?_⟩
  have h₀ := congrFun he 0
  simp only [Function.comp_apply, frame_mulVec, ite_true] at h₀
  exact (neg_neg_of_pos (u.positive i)).not_ge ((v.positive j).le.trans_eq h₀.symm)

theorem tendsto_centers (u v : PositiveWord 2 (Fin 2)) :
    Tendsto (fun k => position (integerMesh k) ∘ centers k u v) atTop
      (𝓝 (Fin.append (frame.mulVec ∘ u.point) v.point)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, centers, Fin.append_left, position_reflect]
    exact (frame_continuous.tendsto _).comp (tendsto_meshSite (u.point i))
  | right i =>
    simp only [Function.comp_apply, centers, Fin.append_right]
    exact tendsto_meshSite (v.point i)

variable {Δ B z D} {G : ScalarStressKernel 2 (Fin 2)}

/-- Only reference words and their translates appear in the positive form. -/
theorem tendsto_pairing (h : ReferenceValue ν Δ B z D G) (u v : PositiveWord 2 (Fin 2)) :
    Tendsto (fun k => pairing ν Δ B z D k u v) atTop (𝓝 (reflectedPairing G u v)) := by
  simp only [pairing_eq_word]
  exact h _ _ _ _ (reflected_distinct u v) (tendsto_centers u v)

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
