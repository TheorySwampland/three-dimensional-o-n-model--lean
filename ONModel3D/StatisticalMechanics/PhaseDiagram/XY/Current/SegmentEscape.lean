module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPair

/-! First-layer witnesses are numbered half-edges at the marked site.
Each is followed away from the mark without reference to its direction
until it leaves the finite box or comes back to the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function

variable {Λ T : Finset Site} (x : ↥Λ) (n : BoxShape Λ) (w : ↥T → SitePair)

def Escapes (j : Index) : Prop :=
  j.2 < siteSize n x j.1 ∧
    ∃ m : ℕ, 0 < m ∧ ((fun p => partialPair w (cross p))^[m] (x.val,j)).1 ∉ Λ ∧
      ∀ i, 0 < i → i < m → ((fun p => partialPair w (cross p))^[i] (x.val,j)).1 ≠ x.val

def FourEscapes : Prop := ∃ j : Fin 4 ↪ Index, ∀ i, Escapes x n w (j i)

theorem escapes_of_trace (j : Index) (hj : j.2 < siteSize n x j.1)
    (p : ℕ → Address) {m : ℕ} (hm : 0 < m) (hzero : p 0 = (x.val,j))
    (hstep : ∀ i, i < m → p (i+1) = partialPair w (cross (p i)))
    (hout : (p m).1 ∉ Λ) (havoid : ∀ i, 0 < i → i < m → (p i).1 ≠ x.val) :
    Escapes x n w j := by
  have he (i : ℕ) (hi : i ≤ m) : (fun q => partialPair w (cross q))^[i] (x.val,j) = p i := by
    induction i with
    | zero => exact hzero.symm
    | succ i ih =>
      rw [iterate_succ_apply',hstep i hi,ih (by omega)]
  refine ⟨hj,m,hm,by rw [he _ le_rfl]; exact hout,?_⟩
  intro i hi hlt
  rw [he i hlt.le]
  exact havoid _ hi hlt

theorem fourEscapes_of_family {I : Type} [Fintype I] (hI : 4 ≤ Fintype.card I)
    (j : I → Index) (hi : Injective j) (he : ∀ i, Escapes x n w (j i)) : FourEscapes x n w := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card I by rwa [Fintype.card_fin])
  exact ⟨f.trans ⟨j,hi⟩,fun i => he (f i)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
