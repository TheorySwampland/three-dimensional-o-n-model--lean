module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average
public import NonzeroQFT.EuclideanPullback
public import NonzeroQFT.RegularityMoment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump

/-! Rigid motion and dilation of magnetic words. Euclidean covariance
applies term by term to the finite expansion in spin components. The
same real dilation multiplier acts on both signs of every word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationRealTestCLM rotationRealTestCLM_apply shiftProbe shiftProbe_apply)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {m n : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}

namespace Word

/-- The positive block uses the complex magnetic field and the negative
block its conjugate. -/
def coefficient (m n : ℕ) : Fin (m+n) → Fin 2 → ℂ :=
  Fin.append (fun _ => ![1,Complex.I]) (fun _ => ![1,-Complex.I])

private theorem expand (ω : Field 2) (f : Fin m → RealTest) (g : Fin n → RealTest) :
    (∏ i, magnetic ω (f i)) * starRingEnd ℂ (∏ j, magnetic ω (g j)) =
      ∑ l : Fin (m+n) → Fin 2, (∏ i, coefficient m n i (l i)) *
        (↑(∏ i, ω (componentTest (l i) (Fin.append f g i))) : ℂ) := by
  let Z (i : Fin (m+n)) (a : Fin 2) :=
    coefficient m n i a * (ω (componentTest a (Fin.append f g i)) : ℂ)
  refine Eq.trans (b := ∏ i, ∑ a, Z i a) ?_ ?_
  · rw [Fin.prod_univ_add, map_prod]
    simp only [Z, Fin.sum_univ_two, coefficient, Fin.append_left, Fin.append_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, magnetic, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    rfl
  · rw [Fintype.prod_sum]
    simp only [Z, Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- Expansion in the real mixed moments, with an arbitrary number of
insertions of either sign. -/
theorem expansion (h : HasProducts μ) (f : Fin m → RealTest) (g : Fin n → RealTest) :
    moment μ (List.ofFn f) (List.ofFn g) =
      ∑ l : Fin (m+n) → Fin 2, (∏ i, coefficient m n i (l i)) *
        (mixedMoment μ (fun i => componentTest (l i) (Fin.append f g i)) : ℂ) := by
  rw [moment_ofFn]
  simp_rw [expand]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_complex_ofReal, mixedMoment]
  · intro l _
    exact (h _ (fun i => componentTest (l i) (Fin.append f g i))).ofReal.const_mul _

private theorem density_prod (r : Spacing) (ω : Field 2) (f : List RealTest) :
    ((f.map (Radial.density r)).map (magnetic ω)).prod =
      (f.map (magnetic (r.val ^ 3 • ω.comp (Dilation.pull r)))).prod := by
  have he (p : RealTest) :
      magnetic ω (Radial.density r p) = magnetic (r.val ^ 3 • ω.comp (Dilation.pull r)) p := by
    rw [Radial.density, magnetic_smul_test, magnetic_smul]
    rfl
  simp only [List.map_map, Function.comp_def, he]

end Word

theorem Input.moment_euclidean (h : Input ν S z μ Δ) (hQ : Q.transpose * Q = 1) (a : Point 2)
    (T : RealTest → RealTest) (hT : ∀ p x, T p x = p (Q.mulVec x + a)) (f g : List RealTest) :
    moment μ (f.map T) (g.map T) = moment μ f g := by
  obtain ⟨M,W,hm,hos,_⟩ := h.reconstructs
  have hp := hasProducts_limit h.limit
  rw [← List.ofFn_get f, ← List.ofFn_get g, List.map_ofFn, List.map_ofFn,
    Word.expansion hp, Word.expansion hp]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  rw [← moment_product hm l (Fin.append (T ∘ f.get) (T ∘ g.get)),
    ← moment_product hm l (Fin.append f.get g.get)]
  apply hos.euclidean _ _ Q a hQ
  intro x
  have he : Fin.append (T ∘ f.get) (T ∘ g.get) = T ∘ (Fin.append f.get g.get) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  simp only [productTest_apply, he, Function.comp_apply, hT]

theorem Input.moment_motion (h : Input ν S z μ Δ) (hQ : Q.transpose * Q = 1) (a : Point 2)
    (f g : List RealTest) :
    moment μ (f.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p))
      (g.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p)) = moment μ f g := by
  refine h.moment_euclidean hQ (-Q.mulVec a) _ (fun p x => ?_) f g
  rw [shiftProbe_apply, rotationRealTestCLM_apply, Matrix.mulVec_sub, sub_eq_add_neg]

theorem Input.moment_translate (h : Input ν S z μ Δ) (a : Point 2) (f g : List RealTest) :
    moment μ (f.map (shiftProbe a)) (g.map (shiftProbe a)) = moment μ f g := by
  refine h.moment_euclidean (Q := 1) (by simp) (-a) _ (fun p x => ?_) f g
  rw [shiftProbe_apply, Matrix.one_mulVec, sub_eq_add_neg]

/-- A unit of test mass at a dilated point contributes one scale weight
for every insertion in the two lists. -/
theorem Input.moment_density (h : Input ν S z μ Δ) (r : Spacing) (f g : List RealTest) :
    moment μ (f.map (Radial.density r)) (g.map (Radial.density r)) =
      ((r.val ^ Δ : ℝ) : ℂ) ^ (f.length + g.length) * moment μ f g := by
  have hT : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have hs : μ.map (fun ω => ω.comp (Dilation.pull r)) =
      μ.map (fun ω => r.val ^ (Δ - 3) • ω) := h.scales r
  have he : moment μ (f.map (Radial.density r)) (g.map (Radial.density r)) =
      moment ((μ.map (fun ω => ω.comp (Dilation.pull r))).map (fun ω => r.val ^ 3 • ω)) f g := by
    simp only [moment, Word.density_prod, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_const_smul _).measurable hT.measurable,
      integral_map ((continuous_const_smul _).comp hT).measurable.aemeasurable
        (continuous_word f g).aestronglyMeasurable]
    rfl
  have hr : r.val ^ 3 * r.val ^ (Δ - 3) = r.val ^ Δ := by
    rw [← Real.rpow_natCast r.val 3, ← Real.rpow_add r.property]
    norm_num
  rw [he, hs, moment_map_smul, moment_map_smul, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
