module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPair

/-! For the two-layer count the second pairing uses the direction `-D`.
The unoriented data record the bond lengths and the two families of
retained pairings. Their compatible orientation choices form finite sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {Λ T : Finset Site}

/-- Reuse the first-layer matching kernel for the reflected second layer. -/
def reverseBox (u : BoxTape Λ) : BoxTape Λ :=
  fun e => ⟨(u e).1,fun j => (!((u e).2 j).2,!((u e).2 j).1)⟩

theorem size_reverseBox (u : BoxTape Λ) : Segment.size (reverseBox u) = Segment.size u := rfl

theorem inbound_reverseBox (u : BoxTape Λ) (x : ↥Λ)
    (j : HalfEdge (lengths (boxSiteTape x u))) :
    inbound (boxSiteTape x (reverseBox u)) j = reverseInbound (boxSiteTape x u) j := by
  simp only [inbound,reverseInbound,boxSiteTape,reverseBox,Bool.not_not]

theorem HasFlux.reverseBox_balanced {u : BoxTape Λ} {a d : ↥Λ → ℤ} (hu : HasFlux u a d)
    (x : ↥Λ) (hx : d x = 0) : Balanced (inbound (boxSiteTape x (reverseBox u))) := by
  have he : inbound (boxSiteTape x (reverseBox u)) = reverseInbound (boxSiteTape x u) :=
    funext (inbound_reverseBox u x)
  rw [he]
  exact hu.reverse_balanced x hx

abbrev Folded (Λ T : Finset Site) := Decorated Λ T × (↥T → SitePair)

abbrev FoldBase (Λ T : Finset Site) :=
  (Segment.BoxShape Λ × (↥T → SitePair)) × (↥T → SitePair)

abbrev FoldIndex (h : T ⊆ Λ) :=
  {b : FoldBase Λ T // Segment.Matches h b.1.1 b.1.2 ∧ Segment.Matches h b.1.1 b.2}

abbrev FoldChoice (n : Segment.BoxShape Λ) := ∀ e, Tape (n e)

def packTape (n : Segment.BoxShape Λ) (a : FoldChoice n) : BoxTape Λ :=
  fun e => ⟨n e,a e⟩

def foldBase (p : Folded Λ T) : FoldBase Λ T :=
  ((Segment.size p.1.1,p.1.2),p.2)

def packFold (b : FoldBase Λ T) (a : FoldChoice b.1.1) : Folded Λ T :=
  ((packTape b.1.1 a,b.1.2),b.2)

theorem foldBase_packFold (b : FoldBase Λ T) (a : FoldChoice b.1.1) :
    foldBase (packFold b a) = b := rfl

def foldEquiv (Λ T : Finset Site) :
    (Σ b : FoldBase Λ T, FoldChoice b.1.1) ≃ Folded Λ T where
  toFun p := packFold p.1 p.2
  invFun p := ⟨foldBase p,fun e => (p.1.1 e).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def FoldAccept (h : T ⊆ Λ) (b : FoldBase Λ T) (d g : ↥Λ → ℤ)
    (a : FoldChoice b.1.1) : Prop :=
  HasFlux (packTape b.1.1 a) (d+g) (d-g) ∧
    BoxFits h (packTape b.1.1 a) b.1.2 ∧ BoxFits h (reverseBox (packTape b.1.1 a)) b.2

theorem FoldAccept.matches {h : T ⊆ Λ} {b : FoldBase Λ T} {d g : ↥Λ → ℤ}
    {a : FoldChoice b.1.1} (ha : FoldAccept h b d g a) :
    Segment.Matches h b.1.1 b.1.2 ∧ Segment.Matches h b.1.1 b.2 :=
  ⟨Segment.matches_of_fits ha.2.1,Segment.matches_of_fits ha.2.2⟩

def pairingFactor (w : ↥T → SitePair) : ℝ :=
  ∏ x : ↥T, (((∑ i, (w x).1 i) / 2).factorial : ℝ)⁻¹

/-- Common weight of every admissible orientation over the given data. -/
def foldWeight (β : ℝ) (b : FoldBase Λ T) : ℝ :=
  weight (fun _ => β/2) b.1.1 /
    (partition (bondCharge Λ) (interaction .red β Λ) 1 *
      partition (bondCharge Λ) (interaction .blue β Λ) 1) *
    pairingFactor b.1.2 * pairingFactor b.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
