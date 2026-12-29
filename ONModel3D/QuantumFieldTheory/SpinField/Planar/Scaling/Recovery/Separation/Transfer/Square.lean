module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Error
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! Mean square control of each factor gives convergence of products
in mean absolute error, even without a common pointwise bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer

open MeasureTheory Filter
open scoped Topology

structure Square {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
    (P : ℕ → Ξ → ℝ) (p : Ξ → ℝ) : Prop where
  fixed : MemLp p 2 ρ
  varying : ∀ n, MemLp (P n) 2 ρ
  limit : Tendsto (fun n => ∫ ξ, (P n ξ - p ξ)^2 ∂ρ) atTop (𝓝 0)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {P Q R : ℕ → Ξ → ℝ} {p q r : Ξ → ℝ}

theorem product_bound (hp : MemLp p 2 ρ) (hq : MemLp q 2 ρ) :
    (∫ x, |p x * q x| ∂ρ) ≤ Real.sqrt (∫ x, (p x)^2 ∂ρ) *
      Real.sqrt (∫ x, (q x)^2 ∂ρ) := by
  have ht : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg ht
    (ae_of_all _ (fun x => abs_nonneg (p x))) (ae_of_all _ (fun x => abs_nonneg (q x)))
    (by simpa using hp.norm) (by simpa using hq.norm)
  simpa only [abs_mul,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using h

def Vanishes (ρ : Measure Ξ) (P : ℕ → Ξ → ℝ) : Prop :=
  (∀ n, Integrable (P n) ρ) ∧ Tendsto (fun n => ∫ x, |P n x| ∂ρ) atTop (𝓝 0)

theorem Vanishes.add (hP : Vanishes ρ P) (hQ : Vanishes ρ Q) :
    Vanishes ρ (fun n x => P n x + Q n x) := by
  refine ⟨fun n => (hP.1 n).add (hQ.1 n),?_⟩
  have h := hP.2.add hQ.2
  rw [zero_add] at h
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h
  rw [← integral_add (hP.1 n).abs (hQ.1 n).abs]
  exact integral_mono ((hP.1 n).add (hQ.1 n)).abs
    ((hP.1 n).abs.add (hQ.1 n).abs) fun x => abs_add_le _ _

theorem Vanishes.neg (hP : Vanishes ρ P) :
    Vanishes ρ (fun n x => -P n x) := by
  exact ⟨fun n => (hP.1 n).neg,by simpa only [abs_neg] using hP.2⟩

theorem Square.mul (hP : Square ρ P p) (hQ : ∀ n, MemLp (Q n) 2 ρ)
    {b : ℝ} (h : Tendsto (fun n => ∫ x, (Q n x)^2 ∂ρ) atTop (𝓝 b)) :
    Vanishes ρ (fun n x => (P n x - p x) * Q n x) := by
  refine ⟨fun n => ((hP.varying n).sub hP.fixed).integrable_mul (hQ n),?_⟩
  have he := hP.limit.sqrt.mul h.sqrt
  rw [Real.sqrt_zero,zero_mul] at he
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => product_bound ((hP.varying n).sub hP.fixed) (hQ n)) he

theorem Square.product (hP : Square ρ P p) (hQ : Square ρ Q q) :
    Vanishes ρ (fun n x => P n x * Q n x - p x * q x) := by
  have h₁ := hP.mul (Q := fun n x => Q n x - q x)
    (fun n => (hQ.varying n).sub hQ.fixed) hQ.limit
  have h₂ := hP.mul (Q := fun _ => q) (fun _ => hQ.fixed) tendsto_const_nhds
  have h₃ := hQ.mul (Q := fun _ => p) (fun _ => hP.fixed) tendsto_const_nhds
  have he : (fun n x => P n x * Q n x - p x * q x) =
      fun n x => (P n x - p x) * (Q n x - q x) + (P n x - p x) * q x +
        (Q n x - q x) * p x := by
    funext n x
    ring
  rw [he]
  exact (h₁.add h₂).add h₃

theorem Square.vanishes [IsFiniteMeasure ρ] (hP : Square ρ P p) :
    Vanishes ρ (fun n x => P n x - p x) := by
  have hv := hP.mul (Q := fun _ _ => 1)
    (fun _ => memLp_const (1:ℝ)) tendsto_const_nhds
  simpa only [mul_one] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer
end
