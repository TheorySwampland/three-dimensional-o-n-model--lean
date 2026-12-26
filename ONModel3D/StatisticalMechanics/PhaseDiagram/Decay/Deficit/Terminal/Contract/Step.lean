module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Marginal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Weight

/-! One step of the contraction in slow/fold.md. A tensor on the current slots
meets a matrix whose input is a subset of those slots. Its outputs are new. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Symmetric Table.Partition

variable {J V : Type} [DecidableEq J] [Fintype J] [DecidableEq V] [Fintype V]
    {D A I : Finset J} {f g : (J → V) → ℝ} {c k : ℝ}

omit [DecidableEq V] [Fintype V] [Fintype J] in
theorem uses_mul (hf : Uses A f) (hg : Uses D g) :
    Uses (A ∪ D) (fun x => f x * g x) := by
  intro x y h
  exact congrArg₂ (· * ·) (hf _ _ fun a ha => h a (mem_union_left _ ha))
    (hg _ _ fun a ha => h a (mem_union_right _ ha))

theorem sumOver_sub (D : Finset J) (f : (J → V) → ℝ) (x : J → V) :
    sumOver D f x = ∑ t : ↥D → V, f (Function.extend Subtype.val t x) := by
  have he : univ.image (Subtype.val : ↥D → J) = D := by ext; simp
  exact (congrArg (fun U => sumOver U f x) he.symm).trans
    (sumOver_image Subtype.val_injective f x)

theorem uses_sumOver (hf : Uses A f) : Uses (A \ I) (sumOver I f) := by
  intro x y h
  rw [sumOver_sub,sumOver_sub]
  refine sum_congr rfl fun t _ => hf _ _ fun a ha => ?_
  by_cases hi : a ∈ I
  · exact (Subtype.val_injective.extend_apply t x ⟨a,hi⟩).trans
      (Subtype.val_injective.extend_apply t y ⟨a,hi⟩).symm
  · have he : ¬ ∃ i : ↥I, i.val = a := by simpa
    rw [Function.extend_apply' _ _ _ he,Function.extend_apply' _ _ _ he]
    exact h a (mem_sdiff.mpr ⟨ha,hi⟩)

theorem sumOver_fixed (hg : Uses D g) (hi : Disjoint D I) :
    sumOver I (fun x => f x * g x) = fun x => sumOver I f x * g x := by
  funext x
  unfold sumOver
  rw [sum_mul]
  refine sum_congr rfl fun y hy => congrArg _ ?_
  exact hg y x fun a ha => (mem_filter.mp hy).2 a (disjoint_left.mp hi ha)

/-- A bound for an operation on the slots in D taking inputs in I. -/
structure Step (D I : Finset J) (g : (J → V) → ℝ) (c : ℝ) : Prop where
  input : I ⊆ D
  support : Uses D g
  nonneg : 0 ≤ c
  image : ∀ A, Disjoint A (D \ I) → ∀ f : (J → V) → ℝ, Uses A f → ∀ x,
    sumOver (D \ I) (fun y => sumOver I (fun z => f z * g z) y ^ 2) x ≤
      c^2 * sumOver I (fun y => f y ^ 2) x

/-- Square norm of the tensor on the slots which have not yet been contracted. -/
structure Current (A : Finset J) (f : (J → V) → ℝ) (k : ℝ) : Prop where
  support : Uses A f
  nonneg : 0 ≤ k
  bound : ∀ x, sumOver A (fun y => f y ^ 2) x ≤ k ^ 2

theorem Step.apply (h : Step D I g c) (hA : Current A f k) (hi : I ⊆ A)
    (hd : Disjoint A (D \ I)) :
    Current ((A \ I) ∪ (D \ I)) (sumOver I fun x => f x * g x) (c*k) := by
  refine ⟨?_,mul_nonneg h.nonneg hA.nonneg,fun x => ?_⟩
  · rw [← union_sdiff_distrib]
    exact uses_sumOver (uses_mul hA.support h.support)
  · rw [sumOver_union (hd.mono_left sdiff_subset),mul_pow]
    refine (sumOver_mono (h.image A hd f hA.support) x).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hA.bound x) (sq_nonneg c)
    have h₂ : sumOver A (fun y => f y ^ 2) x =
        sumOver (A \ I) (sumOver I fun y => f y ^ 2) x := by
      rw [← sumOver_union sdiff_disjoint,sdiff_union_of_subset hi]
    rw [h₂] at h₁
    simpa only [sumOver,mul_sum] using h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
