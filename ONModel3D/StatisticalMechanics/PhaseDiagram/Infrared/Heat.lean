module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source
import Mathlib.Tactic.Module

/-! The lazy nearest-neighbour walk and the finite partial sums of its
potential. All approximants are finitely supported, including the
Laplacian of each partial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+}

def heat : Source N →ₗ[ℝ] Source N := LinearMap.id - (12 : ℝ)⁻¹ • laplace

def potential (n : ℕ) (f : Source N) : Source N :=
  (12 : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (heat ^ j) f

theorem heat_apply (f : Source N) : heat f = f - (12 : ℝ)⁻¹ • laplace f := rfl

theorem heat_shift (f : Source N) :
    heat f = (2 : ℝ)⁻¹ • f + (12 : ℝ)⁻¹ •
      ∑ i : Fin 3, (relocate (step i) f + relocate (-step i) f) := by
  have he : laplace f = (6 : ℝ) • f -
      ∑ i : Fin 3, (relocate (step i) f + relocate (-step i) f) := by
    ext x : 1
    simp only [laplace_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,
      Finsupp.add_apply,relocate_apply,sub_neg_eq_add,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    module
  rw [heat_apply,he]
  module

theorem potential_zero (f : Source N) : potential 0 f = 0 := by
  simp [potential]

theorem potential_succ (n : ℕ) (f : Source N) :
    potential (n+1) f = potential n f + (12 : ℝ)⁻¹ • (heat ^ n) f := by
  rw [potential,potential,Finset.sum_range_succ,smul_add]

theorem laplace_potential (n : ℕ) (f : Source N) :
    laplace (potential n f) = f - (heat ^ n) f := by
  induction n with
  | zero => simp [potential_zero]
  | succ n ih =>
    rw [potential_succ,map_add,map_smul,ih,pow_succ',mul_apply_eq_comp,heat_apply]
    abel

/-- The inverse-Laplacian quadratic form, as the limit of the energies
of the finite partial potentials. -/
def greenForm (f : Source N) : ℝ := ⨆ n : ℕ, cost (potential n f)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
