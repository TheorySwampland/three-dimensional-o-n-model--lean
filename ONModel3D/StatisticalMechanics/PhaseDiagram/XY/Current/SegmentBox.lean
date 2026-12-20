module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSwitch
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentSwitch

/-! Finite diagrams use the same half-edge addresses as the full lattice.
Only the copy counts enter their type. Both ends of every crossing edge
are retained, so an exterior half-edge can be left unpaired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function
open scoped Classical

variable {Λ : Finset Site}

abbrev BoxShape (Λ : Finset Site) := ↥(incidentBonds Λ) → ℕ

def size (u : BoxTape Λ) : BoxShape Λ := fun e => (u e).1

@[simp] theorem size_switchBox (M : BoxMask Λ) (u : BoxTape Λ) :
    size (switchBox M u) = size u := rfl

def siteSize (n : BoxShape Λ) (x : ↥Λ) : Side → ℕ := fun i => n (boxSideBond x i)

theorem siteSize_size (u : BoxTape Λ) (x : ↥Λ) :
    siteSize (size u) x = lengths (boxSiteTape x u) := rfl

def Present (n : BoxShape Λ) (p : Address) : Prop :=
  ∃ e : ↥(incidentBonds Λ), e.val = sideBond p.1 p.2.1 ∧ p.2.2 < n e

abbrev BoxHalf (n : BoxShape Λ) := {p : Address // Present n p}

def copyAddress (e : LatticeBond) (k : ℕ) (b : Bool) : Address :=
  (if b then e.1 else target e,(e.2,b),k)

theorem copyAddress_bond (e : LatticeBond) (k : ℕ) (b : Bool) :
    sideBond (copyAddress e k b).1 (copyAddress e k b).2.1 = e := by
  cases b <;> simp [copyAddress,sideBond,target]

theorem copyAddress_eta (p : Address) :
    copyAddress (sideBond p.1 p.2.1) p.2.2 p.2.1.2 = p := by
  rcases p with ⟨x,⟨i,b⟩,k⟩
  cases b <;> simp [copyAddress,sideBond,target]

theorem cross_copyAddress (e : LatticeBond) (k : ℕ) (b : Bool) :
    cross (copyAddress e k b) = copyAddress e k (!b) := by
  cases b <;> simp [cross,copyAddress,displacement,otherIndex,otherSide,target]

def endpoint (n : BoxShape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (b : Bool) : BoxHalf n :=
  ⟨copyAddress e.val j.val b,⟨e,(copyAddress_bond _ _ _).symm,j.isLt⟩⟩

theorem endpoint_surjective (n : BoxShape Λ) :
    Surjective (fun p : Σ e : ↥(incidentBonds Λ), Fin (n e) × Bool =>
      endpoint n p.1 p.2.1 p.2.2) := by
  intro h
  obtain ⟨e,he,hk⟩ := h.property
  refine ⟨⟨e,⟨_,hk⟩,h.val.2.1.2⟩,Subtype.ext ?_⟩
  change copyAddress e.val h.val.2.2 h.val.2.1.2 = h.val
  rw [he,copyAddress_eta]

instance (n : BoxShape Λ) : Fintype (BoxHalf n) := Fintype.ofSurjective _ (endpoint_surjective n)

variable {n : BoxShape Λ}

def bond (p : BoxHalf n) : ↥(incidentBonds Λ) :=
  ⟨sideBond p.val.1 p.val.2.1,by
    obtain ⟨e,he,_⟩ := p.property
    exact he ▸ e.property⟩

theorem index_lt (p : BoxHalf n) : p.val.2.2 < n (bond p) := by
  obtain ⟨e,he,hk⟩ := p.property
  rw [← show e = bond p from Subtype.ext he]
  exact hk

def point (n : BoxShape Λ) (x : ↥Λ) (j : HalfEdge (siteSize n x)) : BoxHalf n :=
  ⟨(x.val,indexOf j),⟨boxSideBond x j.1,rfl,j.2.isLt⟩⟩

theorem point_endpoint (n : BoxShape Λ) (x : ↥Λ) (j : HalfEdge (siteSize n x)) :
    point n x j = endpoint n (boxSideBond x j.1) j.2 j.1.2 :=
  Subtype.ext (copyAddress_eta (x.val,indexOf j)).symm

theorem point_injective (n : BoxShape Λ) (x : ↥Λ) : Injective (point n x) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have hij : i = j := congrArg (fun p : BoxHalf n => p.val.2.1) h
  subst j
  have hkl : k = l := Fin.ext (congrArg (fun p : BoxHalf n => p.val.2.2) h)
  subst l
  rfl

theorem exists_point (x : ↥Λ) (p : BoxHalf n) (hp : p.val.1 = x.val) :
    ∃ j : HalfEdge (siteSize n x), point n x j = p := by
  have hb : bond p = boxSideBond x p.val.2.1 := by
    apply Subtype.ext
    change sideBond p.val.1 p.val.2.1 = sideBond x.val p.val.2.1
    rw [hp]
  have hk := index_lt p
  rw [hb] at hk
  exact ⟨⟨p.val.2.1,⟨_,hk⟩⟩,Subtype.ext (Prod.ext hp.symm rfl)⟩

def reverseHalf (p : BoxHalf n) : BoxHalf n :=
  ⟨cross p.val,by
    obtain ⟨e,he,hk⟩ := p.property
    refine ⟨e,?_,hk⟩
    exact he.trans (sideBond_other _ _).symm⟩

theorem reverseHalf_invol (n : BoxShape Λ) : Involutive (reverseHalf (n := n)) :=
  fun p => Subtype.ext (cross_involutive p.val)

theorem reverseHalf_ne (p : BoxHalf n) : reverseHalf p ≠ p := by
  intro h
  have he : (!p.val.2.1.2) = p.val.2.1.2 := congrArg (fun z : BoxHalf n => z.val.2.1.2) h
  cases hb : p.val.2.1.2 <;> simp [hb] at he

theorem reverseHalf_endpoint (n : BoxShape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (b : Bool) :
    reverseHalf (endpoint n e j b) = endpoint n e j (!b) :=
  Subtype.ext (cross_copyAddress _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
