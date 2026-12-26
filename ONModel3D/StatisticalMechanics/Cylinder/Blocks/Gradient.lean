module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Gaussian
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Exponential
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Gradient
import Mathlib.Tactic

/-! A fourth-moment estimate for the increment of any translated average in a homogeneous field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Cylinder.Periodic (T)

open PhaseDiagram.Periodic (blockMean)
open Typical.Sample

variable {N L : ℕ+} {n : ℕ} [NeZero n] {β h : ℝ}

theorem gradient_exp (hβ : 0 < β) (hn : Even n) (hL : Even L.val) (a : Fin N) (h : ℝ)
    (c : Fin N) (j : Fin 3) (g : T n L → ℝ) (t : ℝ) :
    (∫ σ, Real.exp (t * test (diff c (step (prismMap n L.val) j)) g σ)
      ∂(Activation.fieldLaw β (prismMap n L.val) a h).toMeasure) ≤
        Real.exp ((t ^ 2 * ∑ i, g i ^ 2) / (2 * β)) := by
  have hh := gaussian hβ hn hL a h c (fun e => if e.2 = j then t * g e.1 else 0)
  simp only [Fintype.sum_prod_type (α₁ := T n L) (α₂ := Fin 3)] at hh
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ite_pow,
    zero_pow (by decide : 2 ≠ 0), mul_pow, mul_assoc, ← mul_sum] at hh
  exact hh

theorem gradient (hβ : 0 < β) (hn : Even n) (hL : Even L.val) (a : Fin N) (h : ℝ)
    (c : Fin N) (j : Fin 3) {B : Finset (T n L)} (hB : B.Nonempty) :
    lpNorm (fun σ => blockMean B σ c -
      blockMean B (torusShift (step (prismMap n L.val) j) σ) c) 4
      (Activation.fieldLaw β (prismMap n L.val) a h).toMeasure ≤
        factor β * √((B.card : ℝ)⁻¹) := by
  let s := √((B.card : ℝ)⁻¹)
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hs : 0 < s := by unfold s; positivity
  have hsq : (B.card : ℝ)⁻¹ = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  let F := test (diff c (step (prismMap n L.val) j)) (uniform B)
  have hc : Continuous F := continuous_test (continuous_diff c _) _
  have he (t : ℝ) (ht : t^2 = s⁻¹^2) :
      (∫ σ, Real.exp (t * F σ) ∂(Activation.fieldLaw β (prismMap n L.val) a h).toMeasure) ≤
        Real.exp (1 / (2 * β)) := by
    have hh := gradient_exp hβ hn hL a h c j (uniform B) t
    rw [uniform_sq hB, hsq, ht, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')] at hh
    exact hh
  simp_rw [← uniform_eq]
  refine exponential hc hs ?_ ?_
  · simpa only [div_eq_inv_mul] using he s⁻¹ rfl
  · simpa only [neg_mul, div_eq_inv_mul] using he (-s⁻¹) (by rw [neg_sq])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
