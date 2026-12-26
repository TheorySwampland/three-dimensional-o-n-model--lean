module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Offset

/-! Separating projected intervals by a common three-valued code for each retained label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor

open Finset

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Merge (Strip Region Offset shares)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : Normal} {x : κ → Site} {r : ℕ} {f : κ → ι → Fin 3}

/-- Codes are weakly ordered by the projection with a gap between distinct classes. -/
def Ordered (x : κ → Site) (n : Normal) (r : ℕ) (f : κ → ι → Fin 3) : Prop :=
  ∀ i k j, f k i < f j i → n.ht (x k) + r ≤ n.ht (x j)

def band (f : κ → ι → Fin 3) (k : κ) : Finset κ :=
  univ.filter fun j => f j = f k

omit [DecidableEq κ] in
theorem mem_band {k j : κ} : j ∈ band f k ↔ f j = f k := by simp [band]

theorem Ordered.strip (h : Ordered x n r f) (hn : IsFace n) (k : κ) :
    Strip x univ (band f k) 0 r := by
  have he : (band f k).Nonempty := ⟨k,mem_band.2 rfl⟩
  obtain ⟨a,ha,h₁⟩ := exists_min_image (band f k) (fun l => n.ht (x l)) he
  obtain ⟨b,hb,h₂⟩ := exists_max_image (band f k) (fun l => n.ht (x l)) he
  refine ⟨subset_univ _,n,hn,n.ht (x a),n.ht (x b),h₁ _ hb,
    fun l hl => ⟨h₁ _ hl,h₂ _ hl⟩,?_⟩
  intro l hl
  have hne : f l ≠ f k := mt mem_band.2 (mem_sdiff.1 hl).2
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hne
  simp only [Nat.cast_zero,mul_zero,add_zero]
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact .inl (h i l a (by rwa [mem_band.1 ha]))
  · exact .inr (h i b l (by rwa [mem_band.1 hb]))

/-- A distinct integer for each finite group code. -/
def number {β : Type} [Fintype β] (z : β) : ℤ := (Fintype.equivFin β z).val

theorem number_inj {β : Type} [Fintype β] : Function.Injective (number (β := β)) := by
  intro x y h
  apply (Fintype.equivFin β).injective
  apply Fin.ext
  exact Int.ofNat_inj.1 h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor
end
