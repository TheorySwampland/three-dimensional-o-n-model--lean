module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.PairPlan

/-! One back endpoint per retained fine label after a simultaneous reflection across the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {S : Finset (Fin f)} {ρ : ℕ}

def single (n : ℕ) {S : Finset (Fin f)} (l : ↥S) : Finset (Endpoint f n) :=
  {(left n S l,false)}

def singles (n : ℕ) (S : Finset (Fin f)) : Finset (Endpoint f n) := S.map (fineEnd n false)

def rear (A : Layout B f) (r : Fin n → Fin B) (z : Tag f n → Mark) (a : Endpoint f n) :=
  reflect A.p (place A.p (A.w ∘ r) z a)

theorem mem_singles {a : Endpoint f n} : a ∈ singles n S ↔ ∃ l : ↥S, a ∈ single n l := by
  simp [singles,single,left_apply,fineEnd_apply,eq_comm]

theorem single_disjoint (l t : ↥S) (hne : l ≠ t) : Disjoint (single n l) (single n t) := by
  have he := (left n S).injective.ne hne
  simp [single,he]

theorem single_rear (hz : z ∈ fineBases A K W r ξ D S) (l : ↥S) :
    rear A r z (left n S l,false) = (z (left n S l)).1 := by
  simp [rear,place,left_apply,fine_diag hz l,reflect_twice]

theorem single_move (hz : z ∈ fineBases A K W r ξ D S) (u : ↥S → Site)
    (l : ↥S) (a : Endpoint f n) (ha : a ∈ single n l) :
    rear A r ((fine A S).draw (left n S) z u) a = rear A r z a + u l := by
  obtain rfl : a = (left n S l,false) := mem_singleton.1 ha
  rw [single_rear hz l]
  simp only [rear,place,Chart.draw_at]
  simp [fine,left_apply,reflect_twice]

theorem single_fixed (u : ↥S → Site) (a : Endpoint f n) (ha : a ∉ singles n S) :
    rear A r ((fine A S).draw (left n S) z u) a = rear A r z a := by
  by_cases ht : a.1 ∈ univ.map (left n S)
  · obtain ⟨l,_,hl⟩ := mem_map.1 ht
    rcases a with ⟨a,t⟩
    obtain rfl : a = left n S l := hl.symm
    cases t
    · exact (ha (mem_singles.2 ⟨l,mem_singleton_self _⟩)).elim
    · simp only [rear, place,Chart.draw_at]
      simp [fine,left_apply]
  · simp only [rear,place,Chart.draw_away _ _ _ _ ht]

theorem rear_gap (h : A.Good g W R k K ε b) (hz : z ∈ sample (A.domain K r) D) :
    Block.Gap (ends D) (Box.front z)ᶜ A.p g (rear A r z) := by
  intro a ha
  obtain ⟨hf,hb⟩ := Box.gap h hz a ha
  simp only [mem_compl,not_not,rear,reflect,Matrix.cons_val_zero]
  constructor
  · intro hh
    have := hb hh
    omega
  · intro hh
    have := hf hh
    omega

theorem first_depth (h : A.Good g W R k K ε b) (hz : z ∈ sample (A.domain K r) D)
    {t : Fin f} (hd : Sum.inl t ∈ D) (ht : t ∉ A.T) :
    A.p + A.w (A.l t) ≤ (z (.inl t)).1 0 := by
  have hv : z (.inl t) ∈ fineSet (A.V t) := (mem_sample.1 hz).1 _ hd
  exact (mem_front₀.1 (h.layers.range _ ((h.ordinary t ht).2.2.1 (mem_product.1 hv).1))).1

theorem single_plane (h : A.Good g W R k K ε b)
    (hz : z ∈ fineBases A K W r ξ D S) (hs : ∀ t ∈ S, Sum.inl t ∈ D)
    (ht : ∀ t ∈ S, t ∉ A.T) (hρ : ρ ≤ g) (hsize : ∀ t ∈ S, A.c t + ρ ≤ A.w (A.l t))
    (u : ↥S → Site) (hu : ∀ t : ↥S, u t ∈ Table.Smooth.box (A.c t))
    (a : Endpoint f n) (ha : a ∈ ends D) :
    A.p + ρ ≤ rear A r ((fine A S).draw (left n S) z u) a 0 ∨
      rear A r ((fine A S).draw (left n S) z u) a 0 ≤ A.p - ρ := by
  have hv := (Resample.pinned_mem.1 (Chart.mem_bases.1 hz).1).1
  by_cases he : a ∈ singles n S
  · obtain ⟨l,hl⟩ := mem_singles.1 he
    rw [single_move hz u l a hl]
    obtain rfl : a = (left n S l,false) := mem_singleton.1 hl
    rw [single_rear hz l,Pi.add_apply,left_apply]
    have := first_depth h hv (hs _ l.2) (ht _ l.2)
    have := (abs_le.1 (Cumulant.Model.mem_box.1 (hu l) 0)).1
    have := hsize _ l.2
    omega
  · rw [single_fixed u a he]
    exact plane (rear_gap h hv) hρ a ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
