module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Mesh

/-! Extra cuts for the top order. Their number is bounded independently of the number of
reports per site. There is a cut before the final report of every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K D m J : ℕ}

def grid (K D : ℕ) : Finset ℕ := (range (K / D + 2)).image (· * D)

theorem grid_count (K D : ℕ) : (grid K D).card ≤ K/D + 2 :=
  card_image_le.trans (card_range _).le

theorem grid_short {M : Mesh K} (hD : 0 < D) (h : grid K D ⊆ M.cut) (i : M.Index) :
    M.next i ≤ i.val + D := by
  have hl := (mem_filter.mp i.property).2
  have hq : i.val / D + 1 ∈ range (K / D + 2) :=
    mem_range.mpr (by have := Nat.div_le_div_right hl.le (c := D); omega)
  have hm : i.val < (i.val / D + 1) * D := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hD
  exact (M.upper i hm (h (mem_image_of_mem _ hq))).trans (by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

/-- The last step at a site. -/
def last (site : Fin K → V) : Finset (Fin K) :=
  {k | ∀ l : Fin K, site l = site k → l ≤ k}

omit [Fintype V] in
theorem last_eq {site : Fin K → V} {i j : Fin K} (hi : i ∈ last site) (hj : j ∈ last site)
    (h : site i = site j) : i = j :=
  le_antisymm ((mem_filter.mp hj).2 _ h) ((mem_filter.mp hi).2 _ h.symm)

theorem last_count (site : Fin K → V) : (last site).card ≤ Fintype.card V := by
  rw [← card_image_of_injOn (f := site) (s := last site) (fun _ hi _ hj h => last_eq hi hj h)]
  exact card_le_univ _

/-- The extra cuts, used only on the top level. -/
def fine (site : Fin K → V) (m J : ℕ) : Finset ℕ :=
  grid K (m / (2*J)) ∪ (last site).image Fin.val

theorem fine_count (site : Fin K → V) (hJ : 0 < J) (hm : 2*J ≤ m)
    (hK : K = Fintype.card V * m) :
    (fine site m J).card ≤ Fintype.card V * (4*J+1) + 2 := by
  let D := m / (2*J)
  have hD : 0 < D := Nat.div_pos hm (by omega)
  have h₁ : m ≤ 4*J*D := by
    have h₂ : m < D*(2*J) + 2*J := Nat.lt_div_mul_add (by omega)
    have h₃ : 2*J ≤ D*(2*J) := Nat.le_mul_of_pos_left _ hD
    nlinarith only [h₂,h₃]
  have h₄ : K / D ≤ Fintype.card V * (4*J) := by
    rw [hK]
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₁)) hD
  refine (card_union_le _ _).trans ((Nat.add_le_add (grid_count _ D)
    (card_image_le.trans (last_count site))).trans ?_)
  rw [mul_add,mul_one]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
