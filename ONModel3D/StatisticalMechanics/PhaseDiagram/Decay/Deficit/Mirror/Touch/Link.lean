module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Stay

/-! The displacement of every endpoint is the movement of its unique retained label, or zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch

open Finset

open MeasureTheory
open Mirror.Insert (Rule)
open Sheet (Motion Window Incidence)
open Signed (Track)
open Cumulant (Family State Reach Dress)
open Cumulant.Model (move Param)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Extend the endpoint sets to the alphabet used by the cumulant tower. -/
def legs (hit : ι → Finset κ) (l : ι) : Finset (Option κ) := (hit l).map .some

def vector (M : Motion R) (hit : ι → Finset κ) (z : ι → α) (k : κ) : Site :=
  ∑ l, if k ∈ hit l then M.shift l (z l) else 0

def travel (M : Motion R) (hit : ι → Finset κ) (G : κ → SpinConfiguration N → ℝ)
    (z : ι → α) (k : κ) (σ : SpinConfiguration N) :=
  G k (Cumulant.Model.move (vector M hit z k) σ)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem legs_disjoint (h : ∀ l t, l ≠ t → Disjoint (hit l) (hit t)) :
    ∀ l t, l ≠ t → Disjoint (legs hit l) (legs hit t) := by
  intro l t hlt
  exact (disjoint_map .some).2 (h l t hlt)

omit [DecidableEq ι] in
theorem vector_eq (h : ∀ l t, l ≠ t → Disjoint (hit l) (hit t)) {l : ι} {k : κ}
    (hk : k ∈ hit l) (z : ι → α) : vector M hit z k = M.shift l (z l) := by
  classical
  rw [vector, sum_eq_single_of_mem l (mem_univ _) (fun t _ ht => ite_eq_right
    (disjoint_right.1 (h t l ht) hk)), ite_eq_left hk]

omit [DecidableEq ι] in
theorem vector_none {k : κ} (hk : ∀ l, k ∉ hit l) (z : ι → α) :
    vector M hit z k = 0 :=
  sum_eq_zero fun l _ => ite_eq_right (hk l)

omit [DecidableEq ι] in
theorem placed (M : Motion R) (h : ∀ l t, l ≠ t → Disjoint (hit l) (hit t))
    (G : κ → SpinConfiguration N → ℝ) (D : Finset κ) :
    Sheet.Placement M hit D (travel M hit G) G := by
  refine ⟨h, fun l k _ hk z σ => ?_,fun k _ z y he => ?_⟩
  · rw [travel, vector_eq h hk]
  · have hv : vector M hit z k = vector M hit y k := by
      refine sum_congr rfl fun l _ => ?_
      split
      · rw [he _ ‹_›]
      · rfl
    funext σ
    rw [travel,travel,hv]

abbrev Choice (R : Rule ι α) := ↥(Fintype.piFinset R.nodes)

variable [DecidableEq α] {T : Track κ (Choice R)}

/-- Labels move one or two protected readings and leave the others unchanged. -/
structure Link (M : Motion R) (hit : ι → Finset κ) (T : Track κ (Choice R)) : Prop where
  disjoint : ∀ l t, l ≠ t → Disjoint (hit l) (hit t)
  incidence : Incidence R hit T.H
  move : ∀ u, ∀ k ∈ T.H,
    T.x u k = T.x T.origin k + vector M (legs hit) u.val (some k)

theorem Link.subset (h : Link M hit T) (l : ι) : hit l ⊆ T.H :=
  (h.incidence l).elim And.left And.left

theorem Link.legs (h : Link M hit T) {D : Finset (Option κ)} (hd : T.H.map .some ⊆ D) :
    Incidence R (Touch.legs hit) D := by
  intro l
  have he : Touch.legs hit l ⊆ D := Subset.trans (map_subset_map.2 (h.subset l)) hd
  rcases h.incidence l with ⟨_,k,hk⟩ | ⟨_,⟨k,k',hk⟩,hp⟩
  · exact .inl ⟨he, some k, by simp [Touch.legs, hk]⟩
  · exact .inr ⟨he,⟨some k,some k',by simp [Touch.legs,hk]⟩,hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
