module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Exact vanishing of the smeared lattice observable

The tensor is invariant under internal reflections, while every linear
magnetic test changes sign under simultaneous spin reversal. The empty
magnetic word is handled separately by lattice centering.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem integral_translate (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    {X : Observable} (hX : Measurable X) :
    (∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hm := (Threshold.reflected hν).1.stationary x
  have hi := integral_map hm.aemeasurable hX.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

theorem readPart_internal (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (A : Tensor) (c : Part) (W : Width) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (σ : SpinConfiguration 2) :
    readPart Δ B z D a k A c W (rotate U σ) = readPart Δ B z D a k A c W σ := by
  have he (R : ℕ+) :=
    template_orthogonal Δ B z R (component A c) U σ (rotate U σ) fun _ => rfl
  cases W <;> simp only [readPart, Pi.smul_apply, he]

theorem readTensor_internal (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) :
    readTensor Δ B z D a k A W (rotate U σ) = readTensor Δ B z D a k A W σ := by
  simp only [readTensor, Pi.add_apply, readPart_internal]

theorem raw_spin_reversal (hS : IsRawField S) (a : Spacing)
    (σ : SpinConfiguration 2) (f : SpinTest 2) :
    S a (rotate (LinearIsometryEquiv.neg ℝ) σ) f = -S a σ f := by
  apply ((hS a).2 _ f).unique
  have he (x : Site) :
      (rotate (LinearIsometryEquiv.neg ℝ) σ x).val = -(σ x).val := rfl
  simp only [he, inner_neg_right, mul_neg]
  exact ((hS a).2 σ f).neg

theorem smeared_empty (hν : IsFreeBoundaryState betaChi ν)
    (S : LatticeFamily) (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (W : Part → Width) (f : Fin 0 → SpinTest 2)
    (A : Point 2 → Tensor) (hA : ∀ y, (A y).IsSymm) :
    smeared ν S Δ B z D a k W f A = 0 := by
  unfold smeared
  refine (tsum_congr (g := fun _ : Site => (0 : ℝ)) fun x => ?_).trans tsum_zero
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [integral_translate hν x (readTensor_continuous Δ B z D a k (A _) W).measurable,
    integral_readTensor (Threshold.reflected hν).1.cubic Δ B z D a k _ (hA _) W, mul_zero]

theorem smeared_odd (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (W : Part → Width) {n : ℕ} (f : Fin n → SpinTest 2) (hn : Odd n)
    (A : Point 2 → Tensor) : smeared ν S Δ B z D a k W f A = 0 := by
  unfold smeared
  refine (tsum_congr (g := fun _ : Site => (0 : ℝ)) fun x => ?_).trans tsum_zero
  let X (σ : SpinConfiguration 2) := readTensor Δ B z D a k (A (position a x)) W (QFTInfra.Lattice.MaximalCorrelation.translate x σ)
  have hx : Measurable X := ((readTensor_bounded Δ B z D a k (A (position a x)) W).translate x).1
  let F (σ : SpinConfiguration 2) := X σ * ∏ i, (z a).val * S a σ (f i)
  have hf : Measurable F :=
    hx.mul (Finset.measurable_fun_prod _ fun i _ => measurable_const.mul
      ((continuous_eval_const (f i)).measurable.comp (hS a).1))
  have hm := (Threshold.reflected hν).2.1 (LinearIsometryEquiv.neg ℝ)
  have hi := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  have he (σ) : X (rotate (LinearIsometryEquiv.neg ℝ) σ) = X σ :=
    readTensor_internal Δ B z D a k (A (position a x)) W (LinearIsometryEquiv.neg ℝ)
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ)
  have ho (σ) : F (rotate (LinearIsometryEquiv.neg ℝ) σ) = -F σ := by
    simp only [F, he, raw_spin_reversal hS, mul_neg, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  simp only [ho, integral_neg] at hi
  exact mul_eq_zero_of_right _ (neg_eq_self.mp hi.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
