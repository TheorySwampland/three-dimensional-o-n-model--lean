module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Product
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! Evaluate the chart kernels. The two edges have ordinary Fourier
transforms. The middle line has the product Laplace transform of an
ordered positive-time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom Complex
open UniqueCFT.GNS.Spectrum.Wick (physics pointWave pointLaplace wordLaplace)

variable {n : ℕ} {s t r : ℝ} {z : ℂ} {f g : Fin n → RealTest}

def realWave (p x : Point 2) : ℂ :=
  exp (I * ((∑ j, p j * x j : ℝ) : ℂ))

theorem real_product (g : Fin n → RealTest) (p : Config 2 n) :
    physics (SchwartzMap.productTensor (JointField.complexify ∘ g)) p =
      ∏ i, ∫ y, (g i y : ℂ) * realWave (p i) y := by
  rw [physics_integral,← integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [SchwartzMap.productTensor_apply,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,
    Finset.prod_mul_distrib]
  rfl

theorem real_wave (s t : ℝ) (z : ℂ)
    (hp : ∀ x i, Tube.point z x i = (hyper t x i : ℂ)) (p x : Point 2) :
    realWave p (s • face false t x) = wave s z p x := by
  rw [realWave,wave,Complex.ofReal_sum,mul_assoc]
  simp only [face,Bool.false_eq_true,ite_false,hp,Pi.smul_apply,smul_eq_mul,ofReal_mul,
    Finset.mul_sum]
  apply congrArg exp
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euclidean_wave (s r : ℝ) (p x : Point 2) :
    pointWave (s • face true (Real.exp r) x) p = wave s (centre r) p x := by
  rw [← wave_lifted,wave,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [Chart.point_centre,lifted,face]
  ring

theorem real_kernel (Δ : ℝ) (hs : 0 < s) (h : Windows f) (ht : t ≠ 0)
    (he : ∀ i, Image false t (f i) (g i)) (hp : ∀ x i, Tube.point z x i = (hyper t x i : ℂ))
    (p : Config 2 n) :
    physics (SchwartzMap.productTensor (JointField.complexify ∘ fun i =>
      stretch Δ (inv_pos.mpr hs) (g i))) p =
      ((|t| : ℝ) : ℂ)^n * kernel s (weights Δ s h) z p := by
  rw [real_product,kernel,← Fin.prod_const]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => angular_slot Δ hs (b := false) (t := t)
    (Chart.hyper_injective ht).injOn
    (Chart.inside h i) (he i) (realWave (p i)) (real_wave s t z hp (p i))

theorem euclidean_kernel (Δ : ℝ) (hs : 0 < s) (h : Windows f) (hr : r < 0)
    (he : ∀ i, Image true (Real.exp r) (f i) (g i)) (p : Config 2 n) :
    wordLaplace (Chart.dilate Δ hs (Chart.ordered h hr he)) p =
      (Real.exp r : ℂ)^n * kernel s (weights Δ s h) (centre r) p := by
  rw [wordLaplace,kernel,← Fin.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv := angular_slot Δ hs (b := true) (t := Real.exp r)
    (Chart.polar_injOn (Real.exp_pos r) (Real.exp_le_one_iff.mpr hr.le))
    (Chart.inside h i) (he i) (fun y => pointWave y (p i)) (euclidean_wave s r (p i))
  rw [abs_of_pos (Real.exp_pos r)] at hv
  rw [pointLaplace]
  refine Eq.trans ?_ hv
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
