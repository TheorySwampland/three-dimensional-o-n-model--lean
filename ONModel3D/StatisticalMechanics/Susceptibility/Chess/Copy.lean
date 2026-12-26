module

public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Family
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Move

/-! Assemble the two translated copies of a lower-half family. Injectivity
keeps pieces in each half disjoint. Pieces from opposite halves are
disjoint because reflection interchanges the two halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open PhaseDiagram StatMech.FrontierA
open Board (Piece)

variable {k R : ℕ} {w : Fin 3 → ℕ} {d : Fin 3} {ι : Type}
  {F : ι → Piece k R} {P Q : Piece k R}

def copies (F : ι → Piece k R) (t : DyadicTorus k) (d : Fin 3) : ι ⊕ ι → Piece k R :=
  Sum.elim (fun a => Board.shift t (F a))
    (fun a => Board.shift t (Board.mirror d (F a)))

theorem disjoint_shift (t : DyadicTorus k) (h : Disjoint P.sites Q.sites) :
    Disjoint (Board.shift t P).sites (Board.shift t Q).sites :=
  (Finset.disjoint_image (Equiv.addLeft t).injective).mpr h

theorem disjoint_mirror (d : Fin 3) (h : Disjoint P.sites Q.sites) :
    Disjoint (Board.mirror d P).sites (Board.mirror d Q).sites :=
  (Finset.disjoint_image (Board.flipVertex d).injective).mpr h

theorem disjoint_across (hf : Fits w F) (hw : w d ≤ 2^(k+1)) (a b : ι) :
    Disjoint (F a).sites (Board.mirror d (F b)).sites := by
  refine Finset.disjoint_left.mpr fun z ha hb => ?_
  obtain ⟨x,hx,rfl⟩ := (Board.mem_mirror d (F b) z).mp hb
  exact (isingTorusReflectSite_not_lower_iff d x).mp (lower hw (hf a _ ha)) (lower hw (hf b _ hx))

theorem separate_copies (hf : Fits w F) (hw : w d ≤ 2^(k+1)) (hs : Separate F)
    (t : DyadicTorus k) : Separate (copies F t d) := by
  rintro (a|a) (b|b) h
  · exact disjoint_shift t (hs a b (fun he => h (congrArg Sum.inl he)))
  · exact disjoint_shift t (disjoint_across hf hw a b)
  · exact disjoint_shift t (disjoint_across hf hw b a).symm
  exact disjoint_shift t (disjoint_mirror d (hs a b (fun he => h (congrArg Sum.inr he))))

theorem fits_copies (hf : Fits w F) (hw : w d ≤ 2^(k+1)) :
    Fits (twice w d) (copies F (offset k w d) d) := by
  rintro (a|a) z hz
  · obtain ⟨x,hx,rfl⟩ := (Board.mem_shift (offset k w d) (F a) z).mp hz
    exact within_shift hw (hf a x hx)
  obtain ⟨y,hy,rfl⟩ :=
    (Board.mem_shift (offset k w d) (Board.mirror d (F a)) z).mp hz
  obtain ⟨x,hx,rfl⟩ := (Board.mem_mirror d (F a) y).mp hy
  exact within_mirror hw (hf a x hx)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
end
