module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source

/-! Translation of sources and additivity of the Dirichlet energy for
separated copies. We keep the support of both the source and its
Laplacian in the translated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {I : Type*}

def pairLinear (u : Site → SpinSpace N) : Source N →ₗ[ℝ] ℝ where
  toFun f := pair f u
  map_add' f g := by
    unfold pair
    exact Finsupp.sum_add_index' (fun _ => inner_zero_left _)
      fun _ _ _ => inner_add_left _ _ _
  map_smul' c f := by
    unfold pair
    rw [Finsupp.sum_smul_index' (h := fun x v => ⟪v,u x⟫_ℝ) (fun _ => inner_zero_left _)]
    simp only [real_inner_smul_left,RingHom.id_apply,smul_eq_mul,Finsupp.sum,Finset.mul_sum]

theorem pair_sum (S : Finset I) (f : I → Source N) (u : Site → SpinSpace N) :
    pair (∑ i ∈ S, f i) u = ∑ i ∈ S, pair (f i) u :=
  map_sum (pairLinear u) _ _

theorem pair_sum_right (f : Source N) (S : Finset I) (g : I → Source N) :
    pair f (∑ i ∈ S, g i : Source N) = ∑ i ∈ S, pair f (g i) := by
  simp only [pair,Finsupp.sum,Finsupp.finsetSum_apply,inner_sum]
  exact Finset.sum_comm

theorem pair_relocate (a : Site) (f : Source N) (u : Site → SpinSpace N) :
    pair (relocate a f) u = pair f (fun x => u (a+x)) := by
  simp only [pair,Finsupp.sum,support_relocate,move,Finset.sum_map,
    Equiv.toEmbedding_apply,Equiv.coe_addLeft,relocate_add_apply]

theorem couple_relocate (a : Site) (f : Source N) (σ : SpinConfiguration N) :
    couple (relocate a f) σ = couple f (shift a σ) :=
  pair_relocate a f (fun x => (σ x).val)

theorem couple_sum (S : Finset I) (f : I → Source N) (σ : SpinConfiguration N) :
    couple (∑ i ∈ S, f i) σ = ∑ i ∈ S, couple (f i) σ :=
  pair_sum S f _

theorem couple_add (f g : Source N) (σ : SpinConfiguration N) :
    couple (f + g) σ = couple f σ + couple g σ :=
  map_add (pairLinear (fun x => (σ x).val)) f g

theorem couple_sub (f g : Source N) (σ : SpinConfiguration N) :
    couple (f - g) σ = couple f σ - couple g σ :=
  map_sub (pairLinear (fun x => (σ x).val)) f g

theorem couple_smul (c : ℝ) (f : Source N) (σ : SpinConfiguration N) :
    couple (c • f) σ = c * couple f σ :=
  map_smul (pairLinear (fun x => (σ x).val)) c f

theorem laplace_relocate (a : Site) (g : Source N) :
    laplace (relocate a g) = relocate a (laplace g) := by
  ext x : 1
  simp only [laplace_apply,relocate_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show x + step i - a = x - a + step i by abel,
    show x - step i - a = x - a - step i by abel]

theorem cost_relocate (a : Site) (g : Source N) : cost (relocate a g) = cost g := by
  rw [cost,laplace_relocate,pair_relocate]
  simp only [relocate_add_apply,cost]

def window (g : Source N) := g.support ∪ (laplace g).support

theorem cost_sum_relocate (g : Source N) (a : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (a i) (window g)) (move (a j) (window g)))
    (S : Finset I) : cost (∑ i ∈ S, relocate (a i) g) = S.card * cost g := by
  rw [cost,map_sum,pair_sum]
  have he (i : I) (hi : i ∈ S) :
      pair (laplace (relocate (a i) g)) (∑ j ∈ S, relocate (a j) g : Source N) = cost g := by
    rw [pair_sum_right,Finset.sum_eq_single_of_mem i hi]
    · exact cost_relocate _ _
    intro j _ hji
    rw [laplace_relocate,pair,Finsupp.sum]
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : x ∈ move (a i) (window g) := by
      rw [support_relocate] at hx
      exact Finset.map_subset_map.mpr Finset.subset_union_right hx
    have hn : x ∉ (relocate (a j) g).support := by
      rw [support_relocate]
      exact fun h => Finset.disjoint_left.mp (hd hji.symm) hx'
        (Finset.map_subset_map.mpr Finset.subset_union_left h)
    simp only [Finsupp.notMem_support_iff.mp hn,inner_zero_right]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
