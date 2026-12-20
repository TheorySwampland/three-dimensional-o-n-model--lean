module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipMask
public import Mathlib.Algebra.BigOperators.Fin

/-! Append two red arrows of opposite orientations at new labels on one
bond. Both signed fluxes are unchanged, including when the original
bond was empty. All old copy readings are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

/-- New labels are `m` and `m + 1`, with zero-based indexing. -/
def extendTape (u : BondTape) : BondTape :=
  ⟨u.1 + 2,fun i =>
    if h : i.val < u.1 then u.2 ⟨i.val,h⟩
    else if i.val = u.1 then (true,true) else (false,false)⟩

theorem extendTape_old (u : BondTape) (k : ℕ) (h : k < u.1) :
    tapeEntry (extendTape u) k = tapeEntry u k := by
  have h' : k < (extendTape u).1 := h.trans (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  rw [tapeEntry,dite_eq_left h',tapeEntry,dite_eq_left h]
  simp [extendTape,h]

theorem extendTape_first (u : BondTape) :
    tapeEntry (extendTape u) u.1 = (true,true) := by
  simp [extendTape,tapeEntry]

theorem extendTape_second (u : BondTape) :
    tapeEntry (extendTape u) (u.1+1) = (false,false) := by
  simp [extendTape,tapeEntry]

theorem sum_extendTape (u : BondTape) (f : Bool × Bool → ℤ) :
    (∑ j, f ((extendTape u).2 j)) = (∑ j, f (u.2 j)) + f (true,true) + f (false,false) := by
  change (∑ j : Fin (u.1+1+1), f ((extendTape u).2 j)) = _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have ho (j : Fin u.1) : (extendTape u).2 j.castSucc.castSucc = u.2 j := by
    simp [extendTape,j.isLt]
  have hp : (extendTape u).2 (Fin.last u.1).castSucc = (true,true) := by simp [extendTape]
  have hm : (extendTape u).2 (Fin.last (u.1+1)) = (false,false) := by simp [extendTape]
  simp only [ho,hp,hm]

theorem edgeFlux_extendTape (u : BondTape) (c : Colour) :
    edgeFlux (extendTape u) c = edgeFlux u c := by
  have ha := sum_extendTape u (fun p => sign p.1)
  have hd := sum_extendTape u (fun p => sign p.2)
  simp only [sum_A,sign_true,sign_false] at ha
  simp only [sum_D,sign_true,sign_false] at hd
  cases c <;> unfold edgeFlux tally <;> omega

def extendAt (ω : Network) (e : LatticeBond) (d : LatticeBond) : BondTape :=
  if d = e then extendTape (ω.1 e) else ω.1 d

theorem extendAt_self (ω : Network) (e : LatticeBond) : extendAt ω e e = extendTape (ω.1 e) :=
  ite_eq_left rfl

theorem extendAt_other (ω : Network) (e : LatticeBond) {d : LatticeBond} (hd : d ≠ e) :
    extendAt ω e d = ω.1 d := ite_eq_right hd

theorem edgeFlux_extendAt (ω : Network) (e d : LatticeBond) (c : Colour) :
    edgeFlux (extendAt ω e d) c = edgeFlux (ω.1 d) c := by
  by_cases h : d = e
  · rw [h,extendAt_self,edgeFlux_extendTape]
  · rw [extendAt_other _ _ h]

theorem siteFlux_extendAt (ω : Network) (e : LatticeBond) (x : Site) (c : Colour) :
    siteFlux (siteTape x (extendAt ω e)) c = siteFlux (siteTape x ω.1) c := by
  simp only [siteFlux,siteTape,edgeFlux_extendAt]

variable {ω : Network} {p : Address}

theorem copyExists_extendAt (e : LatticeBond) (w : Site → SitePair) (h : CopyExists ω p) :
    CopyExists (extendAt ω e,w) p := by
  unfold CopyExists at h ⊢
  by_cases he : sideBond p.1 p.2.1 = e
  · rw [he] at h
    simp only [he,extendAt_self,extendTape]
    omega
  · simpa only [extendAt_other ω e he] using h

theorem copyAt_extendAt (e : LatticeBond) (w : Site → SitePair) (h : CopyExists ω p) :
    copyAt (extendAt ω e,w) p = copyAt ω p := by
  unfold copyAt
  by_cases he : sideBond p.1 p.2.1 = e
  · unfold CopyExists at h
    rw [he] at h
    simp only [he,extendAt_self,extendTape_old _ _ h]
  · simp only [extendAt_other ω e he]

theorem isAt_extendAt {b : Bool} (e : LatticeBond) (w : Site → SitePair) (h : IsAt ω b p) :
    IsAt (extendAt ω e,w) b p := by
  obtain ⟨hk,he⟩ := (isAt_iff_orientation _ _ _).mp h
  exact (isAt_iff_orientation _ _ _).mpr
    ⟨copyExists_extendAt e w hk,(congrArg Prod.fst (copyAt_extendAt e w hk)).trans he⟩

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
