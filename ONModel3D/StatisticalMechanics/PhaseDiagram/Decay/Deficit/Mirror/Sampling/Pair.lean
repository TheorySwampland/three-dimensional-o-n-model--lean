module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.Clear

/-! Incidences and common displacements of the two endpoints of a retained coarse label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {S : Finset (Fin n)} {ρ : ℕ}

def pair (f : ℕ) {S : Finset (Fin n)} (l : ↥S) : Finset (Endpoint f n) :=
  {(right f S l,true),(right f S l,false)}

def pairs (f : ℕ) (S : Finset (Fin n)) : Finset (Endpoint f n) :=
  ends (univ.map (right f S))

theorem mem_pair {l : ↥S} {a : Endpoint f n} : a ∈ pair f l ↔ a.1 = right f S l := by
  rcases a with ⟨a,t⟩
  cases t <;> simp [pair]

theorem mem_pairs {a : Endpoint f n} : a ∈ pairs f S ↔ ∃ l : ↥S, a ∈ pair f l := by
  simp [pairs,ends,mem_over,mem_pair,eq_comm]

theorem pair_disjoint (l t : ↥S) (hne : l ≠ t) : Disjoint (pair f l) (pair f t) := by
  exact disjoint_left.2 fun _ hl ht => hne ((right f S).injective
    ((mem_pair.1 hl).symm.trans (mem_pair.1 ht)))

theorem pair_move (hz : z ∈ coarseBases A K W r ξ D S) (u : ↥S → ℤ) (l : ↥S)
    (a : Endpoint f n) (ha : a ∈ pair f l) :
    place A.p (A.w ∘ r) ((coarse A K S).draw (right f S) z u) a =
      place A.p (A.w ∘ r) z a + axis (8*(A.w (r l):ℤ)*u l) := by
  rcases a with ⟨a,t⟩
  obtain rfl : a = right f S l := mem_pair.1 ha
  simp only [place,Chart.draw_at]
  simp only [coarse,right_apply,Sum.elim_inr,Function.comp_apply,
    coarse_shift hz l,mul_zero,slide_zero]
  exact slide_eq _ _

theorem pair_fixed (K : ℕ) (u : ↥S → ℤ) (a : Endpoint f n) (ha : a ∉ pairs f S) :
    place A.p (A.w ∘ r) ((coarse A K S).draw (right f S) z u) a = place A.p (A.w ∘ r) z a := by
  have h : a.1 ∉ univ.map (right f S) := fun he => ha (mem_over.2 he)
  simp only [place, Chart.draw_away _ _ _ _ h]

theorem pair_domain (hz : z ∈ coarseBases A K W r ξ D S) (hs : ∀ l ∈ S, Sum.inr l ∈ D)
    (u : ↥S → ℤ) (hu : ∀ l, u l ∈ Insert.shifts K) :
    (coarse A K S).draw (right f S) z u ∈ sample (A.domain K r) D := by
  have hv := mem_sample.1 (Resample.pinned_mem.1 (Chart.mem_bases.1 hz).1).1
  refine mem_sample.2 ⟨?_,?_⟩
  · intro a ha
    by_cases hh : a ∈ univ.map (right f S)
    · obtain ⟨l,_,rfl⟩ := mem_map.1 hh
      have ho : z (right f S l) ∈ coarseSet K (A.S (r l)) := hv.1 _ ha
      rw [Chart.draw_at]
      exact mem_product.2 ⟨(mem_product.1 ho).1,mem_product.2
        ⟨(mem_product.1 (mem_product.1 ho).2).1,hu l⟩⟩
    · rw [Chart.draw_away _ _ _ _ hh]
      exact hv.1 _ ha
  · intro a ha
    have he : a ∉ univ.map (right f S) := by
      intro he
      obtain ⟨l,_,rfl⟩ := mem_map.1 he
      exact ha (hs l l.2)
    rw [Chart.draw_away _ _ _ _ he]
    exact hv.2 _ ha

theorem pair_wide (h : A.Good g W R k K ε b) (hg : 1 ≤ g) (hρ : ρ ≤ g)
    (hz : z ∈ coarseBases A K W r ξ D S) (hs : ∀ l ∈ S, Sum.inr l ∈ D)
    (l : ↥S) (a : Endpoint f n) (ha : a ∈ pair f l)
    (j : Endpoint f n) (hj : j ∈ pair f l) (hne : a ≠ j) :
    ¬ Cumulant.Near ρ (place A.p (A.w ∘ r) z a) (place A.p (A.w ∘ r) z j) := by
  have hv := Box.gap h (Resample.pinned_mem.1 (Chart.mem_bases.1 hz).1).1
  have he (t : Bool) : (right f S l,t) ∈ ends D := mem_over.2 (hs l l.2)
  have h₁ := (hv _ (he true)).1 (by simp [right_apply, Box.mem_front, coarse_shift hz l])
  have h₂ := (hv _ (he false)).2 (by simp [right_apply, Box.mem_front, coarse_shift hz l])
  intro hc
  have hh : |(place A.p (A.w ∘ r) z a) 0 - (place A.p (A.w ∘ r) z j) 0| ≤ (ρ:ℤ) := by
    exact_mod_cast hc 0
  have := abs_le.1 hh
  rcases a with ⟨a,t⟩
  rcases j with ⟨j,u⟩
  obtain rfl : a = right f S l := mem_pair.1 ha
  obtain rfl : j = right f S l := mem_pair.1 hj
  cases t <;> cases u <;> first | exact hne rfl | omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
