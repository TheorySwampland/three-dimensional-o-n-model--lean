module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Hit

/-! Three different partners give the tangential rank bound. Repeated partners only need the two-vertex calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {T : ι → ι → Set (ι → Fin 3 → ℝ)}
  {a b : ℝ} {P Q : Finset ι}

open Cumulant.Count (along_rank average_card)
variable [Fintype ι]

theorem three {π : Fin 3 → ι} (hπ : Function.Injective π)
    (hi : ∀ c, π c ≠ i) (h : ∀ c, Hit T i (π c) c) : Earn T i (5/4) := by
  let Q := univ.image π
  have hq : i ∉ Q := by
    intro hi'
    obtain ⟨c,_,hc⟩ := mem_image.mp hi'
    exact hi c hc
  have he : #Q = 3 := by rw [card_image_of_injective _ hπ,card_univ,Fintype.card_fin]
  refine earn hq (average_card he fun A hA => ?_)
  refine Nat.cast_le.mpr ((along_rank hA).trans (Submodule.finrank_mono ?_))
  refine Submodule.span_mono ?_
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨_,hc,h c⟩

theorem third {u : ι} (hj : j ≠ i) (hk : k ≠ i) (hu : u ≠ i) (hjk : j ≠ k)
    (h₁ : Hit T i j 0) (h₂ : Hit T i k 1) (h₃ : Hit T i u 2) :
    Earn T i (7/6) := by
  by_cases hj' : j = u
  · subst u
    exact h₁.more h₃ (by decide) h₂ hj hk hjk
  by_cases hk' : k = u
  · subst u
    exact h₂.more h₃ (by decide) h₁ hk hj hjk.symm
  refine (three (π := ![j,k,u]) ?_ ?_ ?_).mono (by norm_num)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [hjk,hjk.symm,hj',Ne.symm hj',hk',Ne.symm hk']
  · intro c
    fin_cases c <;> first | exact hj | exact hk | exact hu
  · intro c
    fin_cases c <;> first | exact h₁ | exact h₂ | exact h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
