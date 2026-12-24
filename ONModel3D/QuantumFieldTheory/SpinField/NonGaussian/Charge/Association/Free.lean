module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Association.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Average
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The amplitude association between (10) and (11) of the charge criterion.
The second harmonic is affine in the squared first coordinate. The square of
the real magnetic window is a nonnegative combination of two-site products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ}

theorem q_firstSquares (σ : SpinConfiguration 2) (x : Site) :
    q σ x = 2 * firstSquares σ x - 1 := by
  have h := Critical.Amplitude.coords_points σ
  have hr : (XY.point (σ x) : ℂ).re = (σ x).val 0 := congrFun (congrArg Prod.fst h) x
  have hi : (XY.point (σ x) : ℂ).im = (σ x).val 1 := congrFun (congrArg Prod.snd h) x
  rw [q,XY.re,sq,Circle.coe_mul,Complex.mul_re,hr,hi,firstSquares]
  nlinarith only [Critical.AxialComparison.planar_squares (σ x)]

private theorem cov_sum_left {ι : Type} (ν : ProbabilityMeasure (SpinConfiguration 2))
    {f : SpinConfiguration 2 → ℝ} (hf : Continuous f) (D : Finset ι)
    (g : ι → SpinConfiguration 2 → ℝ) (hg : ∀ i, Continuous (g i)) :
    cov ν (fun σ => ∑ i ∈ D, g i σ) f = ∑ i ∈ D, cov ν (g i) f := by
  have he (u v : SpinConfiguration 2 → ℝ) : cov ν u v = cov ν v u := by
    simp only [cov,mul_comm]
  rw [he,cov_sum_right ν hf D g hg]
  exact Finset.sum_congr rfl fun _ _ => he _ _

/-- A continuous increasing amplitude observable has positive association
with the normalized real square at every ferromagnetic free state. -/
theorem square_amplitude_association (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν) (R : ℕ)
    {B : (Site → ℝ) → ℝ} (hc : Continuous B) (hm : Monotone B) :
    0 ≤ cov ν (square ν R) (fun σ => B (firstSquares σ)) := by
  let P (x y : Site) (σ : SpinConfiguration 2) := (σ x).val 0 * (σ y).val 0
  have hp (x y) : Continuous (P x y) := by
    simpa only [P,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
      Critical.continuous_spinProduct (N := 2) (fun _ => 0) ![x,y]
  have hb : Continuous (fun σ => B (firstSquares σ)) := hc.comp continuous_firstSquares
  have hs : square ν R = (fun σ =>
      (weight ν R)^2 * ∑ x ∈ box R, ∑ y ∈ box R, P x y σ) := by
    funext σ
    rw [square_eq, Mesh.boxReading, sq (∑ x ∈ box R, (σ x).val 0), Finset.sum_mul_sum]
  have hscale (c : ℝ) (f g : SpinConfiguration 2 → ℝ) :
      cov ν (fun σ => c * f σ) g = c * cov ν f g := by
    simp only [cov,mul_assoc,integral_const_mul,mul_sub]
  rw [hs,hscale]
  apply mul_nonneg (sq_nonneg _)
  rw [cov_sum_left ν hb (box R) (fun x σ => ∑ y ∈ box R, P x y σ)
    (fun x => continuous_finsetSum _ fun y _ => hp x y)]
  refine Finset.sum_nonneg fun x _ => ?_
  rw [cov_sum_left ν hb (box R) (P x) (hp x)]
  refine Finset.sum_nonneg fun y _ => sub_nonneg.mpr ?_
  simpa only [P,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    free_amplitude_association hβ hν ![x,y] hc hm

/-- The averages may overlap. A zero cardinality gives the constant zero
average, so no nonemptiness or geometric hypothesis is needed. -/
theorem square_average_association [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (R : ℕ) (D E : Finset Site) (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (hg₁ : ∀ y, Monotone (fun x => g x y))
    (hg₂ : ∀ x, Monotone (g x)) :
    0 ≤ cov ν (square ν R) (fun σ => g (average ν R D σ) (average ν R E σ)) := by
  let A (S : Finset Site) (u : Site → ℝ) :=
    (∑ x ∈ S, (2 * u x - 1)) / (scale ν R * S.card)
  have ha (S) : Continuous (A S) := by
    unfold A
    fun_prop
  have hm (S) : Monotone (A S) := by
    intro u v huv
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
      sub_le_sub (mul_le_mul_of_nonneg_left (huv x) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
      (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  have he (S) (σ) : average ν R S σ = A S (firstSquares σ) := by
    simp only [average,A,q_firstSquares]
  simp only [he]
  refine square_amplitude_association NonGaussian.Threshold.beta_pos.le hν R
    (B := fun u => g (A D u) (A E u)) (hg.comp ((ha D).prodMk (ha E))) ?_
  intro u v huv
  exact (hg₁ (A E u) (hm D huv)).trans (hg₂ (A D v) (hm E huv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
