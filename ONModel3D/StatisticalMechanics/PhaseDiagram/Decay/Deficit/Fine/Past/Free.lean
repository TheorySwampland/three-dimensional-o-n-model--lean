module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Place

/-! Only partners in the front strip can obstruct the indicated face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

variable [Fintype ι]

theorem free_inside {C : Finset (Option ι)} (hf : Apart x ∅ (P.gap l) C i)
    (hd : ∀ j ∈ D, some j ∈ C) :
    Mirror.Merge.free (enlarge P) (pairSite p x) (group ι) l
      (insert (left i) (others i D)) (.inl i) := by
  obtain ⟨n,hn,hh,-⟩ := hf
  refine ⟨by simp [left,others,right],n,hn,?_⟩
  intro j hji hj hg
  have he : j ∈ front ι := hg _ (by simp [group])
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  have hne : a ≠ i := fun e => hji (by rw [e]; rfl)
  have ht : left a ∈ others i D := (mem_insert.mp hj).resolve_left fun e => hji (Option.some.inj e)
  rcases mem_union.mp ht with h|h
  · exact hh a hne (hd a (by simpa using h))
  obtain ⟨b,_,hb⟩ := mem_map.mp h
  exact absurd (Option.some.inj hb) Sum.inr_ne_inl

theorem reflect_ball {v w : Site} (hw : w ∈ ball v r) (p : ℤ) :
    reflect p w ∈ ball (reflect p v) r := by
  intro c
  fin_cases c
  · change |(2*p - w 0) - (2*p - v 0)| ≤ _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hw 0
  · exact hw 1
  · exact hw 2

theorem flip_site {v : Site} {F : SpinConfiguration N → ℝ}
    (h : Measurable[sites (ball v r)] F) (p : ℤ) :
    Measurable[sites (ball (reflect p v) r)] fun σ => F (flip p σ) := by
  intro B hB
  obtain ⟨t,ht,he⟩ := h hB
  let m (u : ↥(ball v r)) : ↥(ball (reflect p v) r) := ⟨reflect p u,reflect_ball u.property p⟩
  refine ⟨(fun σ u => σ (m u)) ⁻¹' t, (Measurable.of_eval fun u => measurable_pi_apply (m u)) ht,?_⟩
  exact congrArg (fun s => flip (N := N) p ⁻¹' s) he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
