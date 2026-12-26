module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Color
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density

/-! Separate supports put the whole product test off the coincidence
locus. The reconstructed density then integrates each summand of the
complex spin expansion with its original color coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian MeasureTheory
open QFTInfra.Foundation FirstZero
open Critical.Rotation (productTest productTest_apply moment_product)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {D : Critical.Interaction.Kernel 2} {n : ℕ}

theorem integral (hp : HasProducts μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M D) (p : Fin n → Sign) (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Ball.Separate f) :
    Integrable (fun x => combine D p x * ∏ i, (f i (x i) : ℂ)) ∧
      (∫ ω, probe p f ω ∂μ.toMeasure) = ∫ x, combine D p x * ∏ i, (f i (x i) : ℂ) := by
  obtain ⟨_,hc,hs⟩ := Wick.separated_tensor f hf hd (productTest f) (productTest_apply f)
  have hdens (l : Fin n → Fin 2) := (hk n l).2 (productTest f) hc
    (Set.disjoint_left.mpr fun _ hx hy => hs hx hy)
  let g (l : Fin n → Fin 2) (x : Config 2 n) := color p l * ((D n l x : ℂ) * productTest f x)
  have hg (l : Fin n → Fin 2) : Integrable (g l) := (hdens l).1.const_mul _
  have he : (fun x => combine D p x * ∏ i, (f i (x i) : ℂ)) =
      fun x => ∑ l : Fin n → Fin 2, g l x := by
    funext x
    simp only [combine, Finset.sum_mul, g, productTest_apply, Complex.ofReal_prod, mul_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun l _ => hg l),?_⟩
  rw [expansion hp, integral_finsetSum _ (fun l _ => hg l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Ball.RealWord μ l f : ℂ) = M n l (productTest f) from
    (moment_product hm l f).symm, (hdens l).2]
  exact (integral_const_mul _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
