module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition

/-! The imaginary bond and the fixed-cylinder twist have the same orientation.
Both period offsets are retained when a homogeneous field is added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism

open MeasureTheory
open LeeYang (prior projection)
open FixedCenter.Large (prismMap twist uniform wedge contact)
open LayerBridge.Capacity (exchange)
open Stiffness.Slab (act)

variable {N : ℕ+} {n L : ℕ}

/-- The prompt partition function with an additional real field, with its
coupling outside the inverse-temperature multiplier. -/
def fieldPartition (β : ℝ) (i j : Fin N) (h μ : ℝ) (n L : ℕ) : ℂ :=
  ∫ σ : Prism n L → Spin N,
    Complex.exp ((β : ℂ) * (∑ x, ∑ d : Fin 3,
      bond i j (if d = 0 then μ else 0) (σ x) (σ (x + step d))) +
      ((h * ∑ x, (σ x).val i : ℝ) : ℂ))
    ∂(Measure.pi fun _ : Prism n L => sphereLaw N)

theorem field_zero (β : ℝ) (i j : Fin N) (μ : ℝ) (n L : ℕ) :
    fieldPartition β i j 0 μ n L = partition β i j μ n L := by
  simp only [fieldPartition, zero_mul, Complex.ofReal_zero, add_zero, partition]

theorem target_step (x : Prism n L) (d : Fin 3) :
    FixedCenter.Large.target (prismMap (n+3) (L+3)) (x,d) = x + step d := by
  fin_cases d <;> simp [FixedCenter.Large.target, prismMap, step]

theorem uniform_step (μ : ℝ) (x : Prism n L) (d : Fin 3) :
    μ * uniform (x,d) = if d = 0 then μ else 0 := by simp [uniform]

/-- The positive imaginary wedge term in the definition of the bond is
exactly the one in the twist of the second spin. -/
theorem bond_sum (β : ℝ) (i j : Fin N) (μ : ℝ) (σ : Prism n L → Spin N) :
    (β : ℂ) * (∑ x, ∑ d : Fin 3,
      bond i j (if d = 0 then μ else 0) (σ x) (σ (x + step d))) =
      twist Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) i j
        (fun e => μ * uniform e) σ +
      (exchange Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) σ : ℂ) := by
  rw [twist, exchange, ← Fintype.sum_prod_type (f := fun e : Prism n L × Fin 3 =>
    bond i j (if e.2 = 0 then μ else 0) (σ e.1) (σ (e.1 + step e.2)))]
  simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x, d⟩ _
  rw [target_step, uniform_step]
  simp only [bond, contact, wedge, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

theorem field_twist (β : ℝ) (i j : Fin N) (h μ : ℝ) (n L : ℕ) :
    fieldPartition β i j h μ n L =
      ∫ σ, Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) i j
        (fun e => μ * uniform e) σ) * (Real.exp (act i Prod.fst
          (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) (fun _ => h) σ) : ℂ)
        ∂prior (Prism n L) N := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [bond_sum, Complex.ofReal_exp, ← Complex.exp_add, act, projection, ← Finset.mul_sum,
    Complex.ofReal_add, add_assoc]

theorem partition_twist (β : ℝ) (i j : Fin N) (μ : ℝ) (n L : ℕ) :
    partition β i j μ n L =
      ∫ σ, Complex.exp (twist Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) i j
        (fun e => μ * uniform e) σ) * (Real.exp (act i Prod.fst
          (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) (fun _ => 0) σ) : ℂ)
        ∂prior (Prism n L) N := by
  rw [← field_zero, field_twist]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism
end
