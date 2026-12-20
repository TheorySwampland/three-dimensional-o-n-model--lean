module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Finitely supported vector sources on the cubic lattice. The positive
Laplacian counts both neighbours on each axis. Its quadratic form counts
each undirected edge once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

abbrev Source (N : ℕ+) := Site →₀ SpinSpace N

variable {N : ℕ+}

def step (i : Fin 3) : Site := Pi.single i 1

def relocate (a : Site) : Source N ≃ₗ[ℝ] Source N :=
  Finsupp.domLCongr (Equiv.addLeft a)

theorem relocate_apply (a : Site) (f : Source N) (x : Site) :
    relocate a f x = f (x - a) := by
  change f (-a + x) = _
  rw [add_comm,sub_eq_add_neg]

theorem relocate_add_apply (a : Site) (f : Source N) (x : Site) :
    relocate a f (a+x) = f x := by
  rw [relocate_apply,add_sub_cancel_left]

theorem support_relocate (a : Site) (f : Source N) :
    (relocate a f).support = move a f.support := rfl

def laplace : Source N →ₗ[ℝ] Source N :=
  ∑ i : Fin 3, ((LinearMap.id - (relocate (-step i)).toLinearMap) +
    (LinearMap.id - (relocate (step i)).toLinearMap))

theorem laplace_apply (g : Source N) (x : Site) :
    laplace g x = ∑ i : Fin 3, ((g x - g (x + step i)) + (g x - g (x - step i))) := by
  simp [laplace,LinearMap.sum_apply,Finsupp.finsetSum_apply,relocate_apply]

def pair (f : Source N) (u : Site → SpinSpace N) : ℝ :=
  f.sum fun x v => ⟪v,u x⟫_ℝ

def couple (f : Source N) (σ : SpinConfiguration N) : ℝ :=
  pair f (fun x => (σ x).val)

def cost (g : Source N) : ℝ := pair (laplace g) g

theorem pair_eq_sum (f : Source N) (u : Site → SpinSpace N) {S : Finset Site}
    (hs : f.support ⊆ S) : pair f u = ∑ x ∈ S, ⟪f x,u x⟫_ℝ :=
  Finsupp.sum_of_support_subset f hs _ fun _ _ => inner_zero_left _

theorem continuous_couple (f : Source N) : Continuous (couple f) :=
  continuous_finsetSum f.support fun x _ => continuous_const.inner (𝕜 := ℝ) (continuous_spin N x)

theorem couple_dependsOn (f : Source N) : DependsOn (couple f) (f.support : Set Site) := by
  intro σ τ h
  unfold couple pair
  apply Finsupp.sum_congr
  intro x hx
  simp only [h x hx]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
