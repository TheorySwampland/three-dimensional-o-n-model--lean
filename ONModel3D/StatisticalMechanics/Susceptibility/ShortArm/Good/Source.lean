module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input

/-! A source supported in the centered cube gives exactly the same
test on the larger pattern and on its restriction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good

open Cut (cube emb take Inside)
open ExternalField (Profile source)

variable {N : ℕ+} {b : Profile N} {Λ : Finset Site} {r : ℕ}

theorem center (r : ℕ) : cube 0 r = box r := by simp [cube]

theorem source_take (hi : cube 0 r ⊆ Λ) (hs : ∀ x ∉ box r, b x = 0) (σ : Pattern N Λ) :
    source (box r) b 0 (take hi σ) = source Λ b 0 σ := by
  have hsub : box r ⊆ Λ := by rwa [center] at hi
  let f (x : Site) := ∑ k, b x k * field Λ 0 σ x k
  have hs' : (∑ x ∈ box r, f x) = ∑ x ∈ Λ, f x :=
    Finset.sum_subset hsub fun x _ hx => by simp [f, hs x hx]
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort Λ] at hs'
  refine Eq.trans ?_ (hs'.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    have he : emb hi x = ⟨x.val, hsub x.property⟩ := Subtype.ext (zero_add _)
    simp [f, field, hsub x.property, take, he]
  · exact Finset.sum_congr rfl fun x _ => by simp [f, field, x.property]

theorem inside (hi : cube 0 r ⊆ Λ) (hs : ∀ x ∉ box r, b x = 0) :
    Inside (box r) (fun σ : Pattern N Λ => Real.exp (source Λ b 0 σ)) := by
  intro σ τ he
  have ht : take hi σ = take hi τ := by
    refine funext fun x => he (emb hi x) ?_
    simpa only [emb, zero_add] using x.property
  simp only [← source_take hi hs σ, ← source_take hi hs τ, ht]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good
