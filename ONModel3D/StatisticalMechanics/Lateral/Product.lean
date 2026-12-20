module

public import ONModel3D.StatisticalMechanics.Prism.Ends

/-! A finite array of observables on adjacent rows, with its location
in the free column explicit (ising-ii/lateral.md, lines 16–28). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism

variable {N : ℕ+}
variable (k : Fin 3) (B : Finset Site) (U : ℤ → C(Pattern N B × Pattern N B,ℝ))

def product (s : ℤ) (n : ℕ) : C(SpinConfiguration N,ℝ) :=
  ∏ i ∈ Finset.range n, (U (s+i)).comp ⟨fun σ =>
    (rowAt k B (s+i) σ,rowAt k B (s+i+1) σ),
    (continuous_rowAt _ _ _).prodMk (continuous_rowAt _ _ _)⟩

theorem product_apply (s : ℤ) (n : ℕ) (σ : SpinConfiguration N) :
    product k B U s n σ = ∏ i ∈ Finset.range n, U (s+i)
      (rowAt k B (s+i) σ,rowAt k B (s+i+1) σ) := by
  simp only [product,ContinuousMap.prod_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

theorem product_zero (s : ℤ) : product k B U s 0 = 1 := by simp [product]

theorem product_succ (s : ℤ) (n : ℕ) (σ : SpinConfiguration N) :
    product k B U s (n+1) σ = U s (rowAt k B s σ,rowAt k B (s+1) σ) *
      product k B U (s+1) n σ := by
  rw [product_apply, Finset.prod_range_succ',product_apply]
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ,← add_assoc]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [add_right_comm s (i:ℤ) 1]

theorem depends_product (s : ℤ) (n : ℕ) :
    DependsOn (⇑(product k B U s n)) (column k B s n : Set Site) := by
  intro σ τ he
  rw [product_apply,product_apply]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hh (j : ℕ) (hj : j ≤ n) : rowAt k B (s+j) σ = rowAt k B (s+j) τ :=
    depends_rowAt k B (s+j) fun x hx => he x (level_subset_column k B s hj hx)
  rw [hh i (Finset.mem_range.mp hi).le,show s + (i:ℤ) + 1 = s + (↑(i+1:ℕ):ℤ)
    by omega, hh (i+1) (Finset.mem_range.mp hi)]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
