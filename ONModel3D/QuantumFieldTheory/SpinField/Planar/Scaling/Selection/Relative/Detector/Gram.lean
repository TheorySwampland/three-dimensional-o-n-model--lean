module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment
import Mathlib.Tactic.NormNum

/-! An explicit two-mark realization of a symmetric response matrix
in every finite stationary algebra. Both tests use the original
detector sites. Invertibility of every visible atom follows from
strict positivity of the original block probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector

open Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ι R : Type} [Fintype ι] [CommRing R]

def matrix (G : ι → ι → R) : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R :=
  ∑ i, (LinearMap.proj i).smulRight (∑ j, G i j • (LinearMap.proj j : Dual R (ι → R)))

theorem matrix_apply (G : ι → ι → R) (x y : ι → R) :
    matrix G x y = ∑ i, x i * ∑ j, G i j * y j := by
  simp only [matrix,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

variable [DecidableEq ι]

theorem matrix_unit (G : ι → ι → R) (i j : ι) :
    matrix G (Pi.single i 1) (Pi.single j 1) = G i j := by
  rw [matrix_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,one_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
      Pi.single_eq_same,mul_one]
    exact fun k _ hk => by rw [Pi.single_eq_of_ne hk,mul_zero]
  exact fun k _ hk => by rw [Pi.single_eq_of_ne hk,zero_mul]

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (D : Reference.Detector A E)
    (p : Pattern A → MvPowerSeries ι ℝ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

omit [Fintype ι] in
theorem unit_column (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i) (j : ι) :
    column b D _ (tangent p F M j) = Pi.single j 1 := by
  rw [tangent,← column_map]
  funext i
  rw [Function.comp_apply,← column_variation,hx,map_add,pderiv_C,zero_add]
  by_cases hi : i = j
  · subst i
    rw [pderiv_X_self,map_one,Pi.single_eq_same]
  rw [pderiv_X_of_ne hi,map_zero,Pi.single_eq_of_ne hi]

def realize (G : ι → ι → QuotientRing ι F M) : Kernel A (QuotientRing ι F M) :=
  marks b D (algebraMap ℝ (QuotientRing ι F M) ((2 : ℝ)⁻¹) • matrix G)
    (fun y => read F M ((p ⟨D.sites,y⟩)⁻¹))

theorem gram (G : ι → ι → QuotientRing ι F M) (hs : ∀ i j, G i j = G j i)
    (hp : ∀ x, constantCoeff (p x) ≠ 0)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i) (i j : ι) :
    (realize b D p F M G).gram p i j = G i j := by
  have he (y) : (read F M ∘ p) ⟨D.sites,y⟩ * read F M ((p ⟨D.sites,y⟩)⁻¹) = 1 := by
    rw [Function.comp_apply,← map_mul,MvPowerSeries.mul_inv_cancel _ (hp _),map_one]
  rw [realize,Kernel.gram,paired _ _ _ _ _ he,unit_column b D p F M t hx,
    unit_column b D p F M t hx]
  simp only [LinearMap.smul_apply,smul_eq_mul,matrix_unit]
  rw [hs j i,← add_mul,← map_add,show (2:ℝ)⁻¹ + (2:ℝ)⁻¹ = 1 by norm_num,map_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector
end
