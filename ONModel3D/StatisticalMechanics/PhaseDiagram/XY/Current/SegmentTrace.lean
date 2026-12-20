module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPair

/-! A trace between marks which follows only retained pairings witnesses
an unoriented connection. Only the first address needs to be checked for
occupancy since each subsequent step stays in the finite diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function

variable {Λ T : Finset Site}

theorem present_of_occupied {u : BoxTape Λ} (x : ↥Λ) {b : Bool} {i : Index}
    (h : Occupied (boxSiteTape x u) b i) : Present (size u) (x.val,i) := by
  obtain ⟨j,rfl,_⟩ := h
  exact (point (size u) x j).property

theorem partialPair_restrict (w : Site → SitePair) (p : Address) (hp : p.1 ∈ T) :
    partialPair (fun z : ↥T => w z.val) p = pairAddress w p := by
  rw [partialPair,dite_eq_left hp]
  rfl

theorem connects_symm {hT : T ⊆ Λ} {x y : ↥Λ} {n : BoxShape Λ} {w : ↥T → SitePair}
    (h : connects hT x y n w) : connects hT y x n w := by
  obtain ⟨hs,z,hx,hy⟩ := h
  exact ⟨hs,(boxDiagram hs).mate z,hy,by rw [(boxDiagram hs).mate_invol]; exact hx⟩

theorem connects_of_trace (hT : T ⊆ Λ) {x y : ↥Λ} (hxy : x ≠ y)
    (hx : x.val ∉ T) (hy : y.val ∉ T) {n : BoxShape Λ} {w : ↥T → SitePair}
    (hs : Matches hT n w) (p : ℕ → Address) {m : ℕ} (hm : 0 < m)
    (hp : Present n (p 0)) (hstart : (p 0).1 = x.val) (hend : (cross (p (m-1))).1 = y.val)
    (hnext : ∀ i, i+1 < m → p (i+1) = partialPair w (cross (p i))) :
    connects hT x y n w := by
  let G := boxDiagram hs
  let a : BoxHalf n := ⟨p 0,hp⟩
  have ha : G.pair a = a := (boxDiagram_tip hs a).mpr (hstart.symm ▸ hx)
  have ht (i : ℕ) (hi : i < m) : (G.step^[i] a).val = p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',hnext i hi]
      exact congrArg (partialPair w ∘ cross) (ih (by omega))
  let b := G.rev (G.step^[m-1] a)
  have he : b.val.1 = y.val := by
    change (cross (G.step^[m-1] a).val).1 = y.val
    rw [ht _ (by omega),hend]
  have hb : G.pair b = b := (boxDiagram_tip hs b).mpr (he.symm ▸ hy)
  have hd (z : G.Tip) (hz : atSite hs x z) (hz' : atSite hs y z) : False :=
    hxy (Subtype.ext (Eq.trans (Eq.symm hz) hz'))
  refine ⟨hs,(G.joins_iff (atSite hs x) (atSite hs y) hd).mpr ?_⟩
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,hstart,he,(G.piece_rev _).trans (G.piece_iterate a (m-1))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
