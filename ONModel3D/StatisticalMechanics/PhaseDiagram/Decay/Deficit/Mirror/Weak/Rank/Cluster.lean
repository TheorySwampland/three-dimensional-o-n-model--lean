module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Geometry

/-! A separated cluster consists of either one vertex or two vertices close in both tangential coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

variable {U T : Finset ι}

structure Cluster (x : ι → Site) (Y V : ℝ) (U : Finset ι) : Prop where
  small : #U ≤ 2
  diam : ∀ i ∈ U, ∀ j ∈ U, gap x i j 0 ≤ Y ∧ gap x i j 1 ≤ Y
  far : ∃ i ∈ U, ∃ c, (c = 0 ∨ c = 2) ∧ ∀ j ∉ U, V ≤ gap x i j c

omit [DecidableEq ι] in
theorem Cluster.exists_mem (h : Cluster x Y V U) : U.Nonempty :=
  let ⟨i,hi,_⟩ := h.far; ⟨i,hi⟩

theorem Exposed.cluster (h : Exposed x Y V i) (hy : 0 ≤ Y) :
    ∃ U, Cluster x Y V U ∧ i ∈ U := by
  rcases h with h|⟨j,hj,h₁,h₂,h₃⟩
  · refine ⟨{i},⟨by simp,?_,i,mem_singleton_self _,2,Or.inr rfl,?_⟩,mem_singleton_self _⟩
    · intro u hu v hv
      simp [mem_singleton.mp hu,mem_singleton.mp hv,gap,hy]
    exact fun j hj => h j (fun e => hj (mem_singleton.mpr e))
  refine ⟨{i,j},⟨card_le_two,?_,i,mem_insert_self _ _,0,Or.inl rfl,?_⟩,mem_insert_self _ _⟩
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · simp [gap,hy]
    · exact ⟨h₁,h₂⟩
    · rw [gap_comm,gap_comm _ _ _ 1]
      exact ⟨h₁,h₂⟩
    · simp [gap,hy]
  intro k hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  exact h₃ k hk.1 hk.2

omit [DecidableEq ι] in
theorem Cluster.dist (h : Cluster x Y V U) (hi : i ∈ U) (hj : j ∈ U) (c : Fin 3) :
    gap x i j c ≤ 2*Y := by
  obtain ⟨h₁,h₂⟩ := h.diam i hi j hj
  have hy := (abs_nonneg _).trans h₁
  fin_cases c
  · exact h₁.trans (by linarith)
  · exact h₂.trans (by linarith)
  change gap x i j 2 ≤ _
  rw [gap,coord_sum,coord_sum,abs_le]
  rw [gap,coord₁,coord₁,abs_le] at h₁
  rw [gap,coord₂,coord₂,abs_le] at h₂
  constructor <;> linarith

omit [DecidableEq ι] in
theorem Cluster.unique (h : Cluster x Y V U) (h' : Cluster x Y V T) (hy : 4*Y < V)
    (hi : i ∈ U) (hi' : i ∈ T) : T ⊆ U := by
  obtain ⟨a,ha,c,_,hc⟩ := h.far
  intro j hj
  by_contra hn
  have hh : gap x a j c ≤ 2*Y + 2*Y :=
    (abs_sub_le _ (coord c (x i)) _).trans (add_le_add (h.dist ha hi c) (h'.dist hi' hj c))
  linarith [hc j hn]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
