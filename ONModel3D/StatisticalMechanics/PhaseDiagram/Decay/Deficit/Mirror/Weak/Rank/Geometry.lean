module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Triple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Class

/-! Keep the two tangential coordinates of each grid point. The third test uses their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

/-- Tangential projection of a box number. -/
def coord (c : Fin 3) (z : Site) : ℝ := Cumulant.Count.pair (along c) (fun k => (z k:ℝ))

theorem coord₁ (z : Site) : coord 0 z = z 1 := by
  simp [coord,Cumulant.Count.pair,Fin.sum_univ_three,along,direction,integer]

theorem coord₂ (z : Site) : coord 1 z = z 2 := by
  simp [coord,Cumulant.Count.pair,Fin.sum_univ_three,along,direction,integer]

theorem coord_sum (z : Site) : coord 2 z = z 1 + (z 2:ℝ) := by
  simp [coord,Cumulant.Count.pair,Fin.sum_univ_three,along,direction,integer]

def gap (x : ι → Site) (i j : ι) (c : Fin 3) := |coord c (x i) - coord c (x j)|

omit [DecidableEq ι] in
theorem gap_comm (x : ι → Site) (i j : ι) (c : Fin 3) :
    gap x i j c = gap x j i c := abs_sub_comm _ _

/-- A vertex with a partner in each of the two coordinate directions. -/
def Paired (x : ι → Site) (Y : ℝ) (i : ι) :=
  (∃ j, j ≠ i ∧ gap x i j 0 ≤ Y) ∧ (∃ j, j ≠ i ∧ gap x i j 1 ≤ Y)

def Solo (x : ι → Site) (V : ℝ) (i : ι) := ∀ j, j ≠ i → V ≤ gap x i j 2

def Twin (x : ι → Site) (Y V : ℝ) (i j : ι) :=
  j ≠ i ∧ gap x i j 0 ≤ Y ∧ gap x i j 1 ≤ Y ∧ ∀ k, k ≠ i → k ≠ j → V ≤ gap x i k 0

def Exposed (x : ι → Site) (Y V : ℝ) (i : ι) := Solo x V i ∨ ∃ j, Twin x Y V i j

variable [Fintype ι] {T : ι → ι → Set (ι → Fin 3 → ℝ)}

theorem Paired.base (h : Paired x Y i) (hh : ∀ j c, j ≠ i → gap x i j c ≤ Y → Hit T i j c) :
    Earn T i 1 := by
  obtain ⟨⟨j,hj,h₁⟩,⟨k,hk,h₂⟩⟩ := h
  exact (hh j _ hj h₁).base (hh k _ hk h₂) (by decide) hj hk

theorem Paired.more (h : Paired x Y i) (hv : Y ≤ V) (hn : ¬ Exposed x Y V i)
    (hh : ∀ j c, j ≠ i → gap x i j c ≤ V → Hit T i j c) :
    Earn T i (7/6) := by
  obtain ⟨⟨j,hj,h₁⟩,⟨k,hk,h₂⟩⟩ := h
  have hx := hh j 0 hj (h₁.trans hv)
  have hy := hh k 1 hk (h₂.trans hv)
  by_cases he : j = k
  · subst k
    have h₃ : ¬ ∀ u, u ≠ i → u ≠ j → V ≤ gap x i u 0 :=
      fun ht => hn (.inr ⟨j,hj,h₁,h₂,ht⟩)
    push Not at h₃
    obtain ⟨u,hu,huj,h₃⟩ := h₃
    exact hx.more hy (by decide) (hh u 0 hu h₃.le) hj hu huj.symm
  have h₃ : ¬ ∀ u, u ≠ i → V ≤ gap x i u 2 := fun ht => hn (.inl ht)
  push Not at h₃
  obtain ⟨u,hu,h₃⟩ := h₃
  exact third hj hk hu he hx hy (hh u 2 hu h₃.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
