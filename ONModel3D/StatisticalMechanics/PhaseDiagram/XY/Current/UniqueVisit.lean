module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbitEvent

/-! A connection always has a finite witnessing segment. Take the shortest
forward walk between the marked sites in one of the two possible orders.
Its interior visits neither mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {ω ω' : Network} {R S : Finset Site} {x y : Site}

/-- A positive-length segment with no other visits to either endpoint. -/
def SegmentIn (ω : Network) (R : Finset Site) (x y : Site) : Prop :=
  ∃ (p : Address) (n : ℕ), 0 < n ∧ p.1 = x ∧ ((successor ω)^[n] p).1 = y ∧
    (∀ i ≤ n, ((successor ω)^[i] p).1 ∈ R ∧ IsAt ω false ((successor ω)^[i] p)) ∧
    ∀ i, 0 < i → i < n → ((successor ω)^[i] p).1 ≠ x ∧ ((successor ω)^[i] p).1 ≠ y

def ConnectedIn (ω : Network) (R : Finset Site) (x y : Site) : Prop :=
  SegmentIn ω R x y ∨ SegmentIn ω R y x

theorem SegmentIn.mono (h : SegmentIn ω R x y) (hR : R ⊆ S) : SegmentIn ω S x y := by
  obtain ⟨p,n,hn,hx,hy,hp,hi⟩ := h
  exact ⟨p,n,hn,hx,hy,fun i h => ⟨hR (hp i h).1,(hp i h).2⟩,hi⟩

theorem ConnectedIn.mono (h : ConnectedIn ω R x y) (hR : R ⊆ S) : ConnectedIn ω S x y :=
  h.imp (fun h => h.mono hR) (fun h => h.mono hR)

theorem SegmentIn.connected (h : SegmentIn ω R x y) : Connected ω x y := by
  obtain ⟨p,n,_,rfl,rfl,hp,_⟩ := h
  refine ⟨p.2,((successor ω)^[n] p).2,(hp 0 (Nat.zero_le _)).2,(hp n le_rfl).2,↑n,?_⟩
  rw [zpow_natCast]
  rfl

theorem ConnectedIn.connected (h : ConnectedIn ω R x y) : Connected ω x y := by
  rcases h with h | h
  · exact h.connected
  · obtain ⟨i,j,hij⟩ := h.connected
    exact ⟨j,i,hij.symm⟩

private theorem exists_segmentIn (hω : Valid ω) (hxy : x ≠ y) (p : Address) (hp : IsAt ω false p)
    (hx : p.1 = x) (m : ℕ) (hy : ((successor ω)^[m] p).1 = y) :
    ∃ R : Finset Site, SegmentIn ω R x y := by
  classical
  let P := fun n : ℕ => ∃ q : Address,
    IsAt ω false q ∧ q.1 = x ∧ ((successor ω)^[n] q).1 = y
  have hP : ∃ n, P n := ⟨m,p,hp,hx,hy⟩
  let n := Nat.find hP
  obtain ⟨q,hq,hqx,hqy⟩ := Nat.find_spec hP
  have hn : 0 < n := by
    by_contra! hz
    have he : Nat.find hP = 0 := Nat.eq_zero_of_le_zero hz
    rw [he,Function.iterate_zero_apply] at hqy
    exact hxy (hqx.symm.trans hqy)
  have ho (i : ℕ) : IsAt ω false ((successor ω)^[i] q) := by
    induction i with
    | zero => exact hq
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.successor hω
  let R := (Finset.range (n+1)).image (fun i => ((successor ω)^[i] q).1)
  refine ⟨R,q,n,hn,hqx,hqy,fun i hi =>
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,ho i⟩,?_⟩
  intro i hi hin
  constructor
  · intro he
    apply Nat.find_min hP (show n-i < n by omega)
    refine ⟨(successor ω)^[i] q,ho i,he,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hin.le]
    exact hqy
  · exact fun he => Nat.find_min hP hin ⟨q,hq,hqx,he⟩

theorem connected_iff_exists_connectedIn (hω : Valid ω) (hxy : x ≠ y) :
    Connected ω x y ↔ ∃ R : Finset Site, ConnectedIn ω R x y := by
  constructor
  · rintro ⟨i,j,hi,hj,n,hn⟩
    match n with
    | (k : ℕ) =>
      rw [zpow_natCast] at hn
      obtain ⟨R,hR⟩ := exists_segmentIn hω hxy (x,i) hi rfl k
        (congrArg Prod.fst hn)
      exact ⟨R,.inl hR⟩
    | .negSucc k =>
      rw [zpow_negSucc,Equiv.Perm.inv_eq_iff_eq] at hn
      obtain ⟨R,hR⟩ := exists_segmentIn hω hxy.symm (y,j) hj rfl (k+1)
        (congrArg Prod.fst hn.symm)
      exact ⟨R,.inr hR⟩
  · rintro ⟨R,hR⟩
    exact hR.connected

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
