module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Network

/-! Occupied half-edges have permanent countable addresses. Crossing a
bond and taking the local partner are two involutions. Their composite
permutes the actual departures on every compatible network. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

abbrev Index := Side × ℕ

abbrev Address := Site × Index

def indexOf {n : Side → ℕ} (j : HalfEdge n) : Index := (j.1,j.2.val)

/-- An unused index stays fixed. The action on genuine half-edges is
the exact partner stored at the site. -/
def pairIndex (w : SitePair) (j : Index) : Index :=
  if h : j.2 < w.1 j.1 then indexOf (w.2.val ⟨j.1,⟨j.2,h⟩⟩) else j

theorem pairIndex_indexOf (w : SitePair) (j : HalfEdge w.1) :
    pairIndex w (indexOf j) = indexOf (w.2.val j) := by
  have h : (indexOf j).2 < w.1 (indexOf j).1 := j.2.isLt
  rw [pairIndex,dite_eq_left h]
  rfl

theorem pairIndex_involutive (w : SitePair) : Function.Involutive (pairIndex w) := by
  intro j
  by_cases h : j.2 < w.1 j.1
  · let i : HalfEdge w.1 := ⟨j.1,⟨j.2,h⟩⟩
    change pairIndex w (pairIndex w (indexOf i)) = indexOf i
    rw [pairIndex_indexOf,pairIndex_indexOf,w.2.property.1]
  · have hfix : pairIndex w j = j := dite_eq_right h
    rw [hfix,hfix]

def displacement (i : Side) : Site :=
  if i.2 then Pi.single i.1 1 else -Pi.single i.1 1

def otherSide (i : Side) : Side := (i.1,!i.2)

def otherIndex (j : Index) : Index := (otherSide j.1,j.2)

theorem displacement_other (i : Side) : displacement (otherSide i) = -displacement i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [displacement,otherSide]

theorem sideBond_other (x : Site) (i : Side) :
    sideBond (x + displacement i) (otherSide i) = sideBond x i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [sideBond,displacement,otherSide,sub_eq_add_neg]

def cross (p : Address) : Address := (p.1 + displacement p.2.1,otherIndex p.2)

theorem cross_involutive : Function.Involutive cross := by
  rintro ⟨x,j⟩
  have ho : otherIndex (otherIndex j) = j := by simp [otherIndex,otherSide]
  change (x + displacement j.1 + displacement (otherSide j.1),otherIndex (otherIndex j)) = (x,j)
  rw [displacement_other,ho,add_assoc,add_neg_cancel,add_zero]

def pairAddress (w : Site → SitePair) (p : Address) : Address :=
  (p.1,pairIndex (w p.1) p.2)

theorem pairAddress_involutive (w : Site → SitePair) : Function.Involutive (pairAddress w) := by
  rintro ⟨x,j⟩
  exact Prod.ext rfl (pairIndex_involutive (w x) j)

def successor (ω : Network) (p : Address) : Address := pairAddress ω.2 (cross p)

def predecessor (ω : Network) (p : Address) : Address := cross (pairAddress ω.2 p)

theorem predecessor_successor (ω : Network) (p : Address) : predecessor ω (successor ω p) = p := by
  rw [predecessor,successor,pairAddress_involutive ω.2 (cross p),cross_involutive p]

theorem successor_predecessor (ω : Network) (p : Address) : successor ω (predecessor ω p) = p := by
  rw [successor,predecessor,cross_involutive (pairAddress ω.2 p),pairAddress_involutive ω.2 p]

def stepPerm (ω : Network) : Equiv.Perm Address :=
  ⟨successor ω,predecessor ω,predecessor_successor ω,successor_predecessor ω⟩

/-- The flag is true on arrivals and false on departures. -/
def Occupied (s : SiteTape) (b : Bool) (j : Index) : Prop :=
  ∃ i : HalfEdge (lengths s), indexOf i = j ∧ inbound s i = b

def orientation (b d : Bool) : Bool := if b then !d else d

private theorem orientation_iff (c d b : Bool) :
    (if d then !c else c) = b ↔ c = orientation b d := by
  cases c <;> cases d <;> cases b <;> decide

theorem inbound_eq_iff (s : SiteTape) (i : HalfEdge (lengths s)) (b : Bool) :
    inbound s i = b ↔ ((s i.1).2 i.2).1 = orientation b i.1.2 :=
  orientation_iff _ _ _

theorem occupied_iff (s : SiteTape) (b : Bool) (j : Index) :
    Occupied s b j ↔
      ∃ h : j.2 < (s j.1).1, ((s j.1).2 ⟨j.2,h⟩).1 = orientation b j.1.2 := by
  constructor
  · rintro ⟨i,rfl,hi⟩
    exact ⟨i.2.isLt,(inbound_eq_iff s i b).mp hi⟩
  · rintro ⟨h,hi⟩
    exact ⟨⟨j.1,⟨j.2,h⟩⟩,rfl,(inbound_eq_iff s ⟨j.1,⟨j.2,h⟩⟩ b).mpr hi⟩

theorem Occupied.pair {s : SiteTape} {b : Bool} {j : Index} {w : SitePair}
    (hj : Occupied s b j) (hw : Fits s w) : Occupied s (!b) (pairIndex w j) := by
  obtain ⟨p,hp,rfl⟩ := hw
  obtain ⟨i,rfl,hi⟩ := hj
  rw [pairIndex_indexOf]
  exact ⟨p.val i,rfl,(hp i).trans (congrArg Bool.not hi)⟩

theorem orientation_other (b : Bool) (i : Side) :
    orientation (!b) (otherSide i).2 = orientation b i.2 := by
  cases b <;> simp [orientation,otherSide]

def HasCopy (u : BondTape) (k : ℕ) (d : Bool) : Prop :=
  ∃ h : k < u.1, (u.2 ⟨k,h⟩).1 = d

theorem occupied_iff_copy (s : SiteTape) (b : Bool) (j : Index) :
    Occupied s b j ↔ HasCopy (s j.1) j.2 (orientation b j.1.2) :=
  occupied_iff s b j

theorem occupied_other (u : LatticeBond → BondTape) (x : Site) (b : Bool) (j : Index) :
    Occupied (siteTape (x + displacement j.1) u) (!b) (otherIndex j) ↔
      Occupied (siteTape x u) b j := by
  simp only [occupied_iff_copy,siteTape,otherIndex,sideBond_other,orientation_other]

def IsAt (ω : Network) (b : Bool) (p : Address) : Prop := Occupied (siteTape p.1 ω.1) b p.2

variable {ω : Network} {p : Address} {b : Bool}

theorem IsAt.crossed (hp : IsAt ω b p) : IsAt ω (!b) (cross p) :=
  (occupied_other ω.1 p.1 b p.2).mpr hp

theorem IsAt.paired (hp : IsAt ω b p) (h : Valid ω) : IsAt ω (!b) (pairAddress ω.2 p) :=
  Occupied.pair hp (h p.1)

theorem IsAt.successor (hp : IsAt ω b p) (h : Valid ω) : IsAt ω b (successor ω p) := by
  simpa only [Bool.not_not,Label.successor] using hp.crossed.paired h

theorem IsAt.predecessor (hp : IsAt ω b p) (h : Valid ω) : IsAt ω b (predecessor ω p) := by
  simpa only [Bool.not_not,Label.predecessor] using (hp.paired h).crossed

theorem measurable_pairAddress (p : Address) :
    Measurable fun ω : Network => pairAddress ω.2 p :=
  (measurable_of_countable (fun w : SitePair => (p.1,pairIndex w p.2))).comp
    ((measurable_pi_apply p.1).comp measurable_snd)

theorem measurable_successor (p : Address) : Measurable fun ω : Network => successor ω p :=
  measurable_pairAddress (cross p)

theorem measurable_predecessor (p : Address) : Measurable fun ω : Network => predecessor ω p :=
  (measurable_of_countable cross).comp (measurable_pairAddress p)

theorem measurableSet_isAt (b : Bool) (p : Address) :
    MeasurableSet {ω : Network | IsAt ω b p} :=
  ((measurable_siteTape p.1).comp measurable_fst)
    (show MeasurableSet {s : SiteTape | Occupied s b p.2} from .of_discrete)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
