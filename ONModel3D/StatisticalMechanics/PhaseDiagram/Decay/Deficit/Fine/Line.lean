module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Cut

/-! A failed projection test specifies a single short affine interval.
The two choices of offset at its ends are encoded separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Model

/-- A partner, two coordinates (the same for an axis), the sign for a
diagonal and two choices of endpoint. -/
abbrev Line (ι : Type) := ι × Fin 3 × Fin 3 × Bool × Bool × Bool

variable {ι : Type} {x y z : ι → Site} {i : ι} {g : ℝ}

namespace Line

def lead (t : Line ι) : Fin 3 := t.2.1

def height (t : Line ι) (u : Site) : ℤ :=
  if t.lead = t.2.2.1 then 2 * u t.lead else
    u t.lead + (if t.2.2.2.1 then 1 else -1) * u t.2.2.1

def pick (b : Bool) (x z : Site) : Site := if b then x + z else x

def coord (t : Line ι) (x z : ι → Site) (i : ι) : ℤ :=
  t.height (pick t.2.2.2.2.1 (x i) (z i)) - t.height (pick t.2.2.2.2.2 (x t.1) (z t.1))

theorem card [Fintype ι] : Fintype.card (Line ι) = 72 * Fintype.card ι := by
  simp [Line, Fintype.card_prod]
  ring

theorem height_inj (t : Line ι) {u v : Site} (h : t.height u = t.height v)
    (he : ∀ a, a ≠ t.lead → u a = v a) : u = v := by
  funext a
  by_cases ha : a = t.lead
  · subst a
    unfold height at h
    split at h
    · omega
    · rename_i hne
      rw [he _ (Ne.symm hne)] at h
      exact add_right_cancel h
  exact he a ha

theorem coord_inj (t : Line ι) (h : t.coord x z i = t.coord y z i) (hp : x t.1 = y t.1)
    (he : ∀ a, a ≠ t.lead → x i a = y i a) : x i = y i := by
  unfold coord at h
  rw [hp] at h
  have hh := t.height_inj (sub_left_inj.mp h) (fun a ha => by
    unfold pick
    split <;> simp [he a ha])
  unfold pick at hh
  split at hh
  · exact add_right_cancel hh
  exact hh

variable [DecidableEq ι]

theorem pick_eq (x z : ι → Site) (i : ι) (U : Finset ι) :
    pick (decide (i ∈ U)) (x i) (z i) = shifted x z U i := by simp [pick,shifted]

/-- If a label is not protected, record one violating projection and its partner. -/
theorem of_failure (h : ¬Clear x z g i) :
    ∃ t : Line ι, t.1 ≠ i ∧ |(t.coord x z i:ℝ)| ≤ g := by
  unfold Clear at h
  push Not at h
  obtain ⟨U,k,hk,n,hn,he⟩ := h
  have ht (c a : Fin 3) (b : Bool)
      (heq : ∀ u, height (k,c,a,b,decide (i ∈ U),decide (k ∈ U)) u = n.ht u) :
      ∃ t : Line ι, t.1 ≠ i ∧ |(t.coord x z i:ℝ)| ≤ g := by
    refine ⟨(k,c,a,b,decide (i ∈ U),decide (k ∈ U)), hk, ?_⟩
    simp only [coord, heq, pick_eq]
    exact he.le
  rcases hn with ⟨a,rfl⟩ | ⟨c,a,hca,s,hs,rfl⟩
  · exact ht a a true fun u => by simp only [height,lead,↓reduceIte]; rfl
  rcases hs with rfl | rfl
  · exact ht c a true fun u => by simp only [height,lead,hca,↓reduceIte]; rfl
  · exact ht c a false fun u => by simp only [height,lead,hca,↓reduceIte]; rfl

end Line

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
