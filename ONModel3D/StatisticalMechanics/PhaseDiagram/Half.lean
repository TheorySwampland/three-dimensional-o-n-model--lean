module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Shifted

/-! Decompose periodic vector-spin configurations into two reflected
halves. The half-space weights and boundary features use only the real
Dirichlet form and the geometric identities of the dyadic torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

abbrev Half (k : ℕ) (i : Fin 3) := IsingTorusLowerSite (k := k) i
abbrev HalfConfig (N : ℕ+) (k : ℕ) (i : Fin 3) := Half k i → Spin N
abbrev HalfField (N : ℕ+) (k : ℕ) (i : Fin 3) := Fin N → Half k i → ℝ

def halfEquiv (k : ℕ) (i : Fin 3) : Half k i ⊕ Half k i ≃ DyadicTorus k where
  toFun := Sum.elim Subtype.val (fun x => isingTorusReflectSite i x.val)
  invFun x := if h : isingTorusInLowerHalf i x then .inl ⟨x,h⟩
    else .inr ⟨isingTorusReflectSite i x,(isingTorusReflectSite_not_lower_iff i x).mpr h⟩
  left_inv u := by
    cases u with
    | inl x =>
      dsimp only
      split
      · rfl
      · exact (‹¬ _› x.property).elim
    | inr x =>
      have hn : ¬ isingTorusInLowerHalf i (isingTorusReflectSite i x.val) :=
        fun h => (isingTorusReflectSite_not_lower_iff i x.val).mp h x.property
      dsimp only
      split
      · exact (hn ‹_›).elim
      apply congrArg Sum.inr
      apply Subtype.ext
      exact isingTorusReflectSite_involutive i x.val
  right_inv x := by
    dsimp only
    split
    · rfl
    · exact isingTorusReflectSite_involutive i x

variable {i : Fin 3}

def lower (i : Fin 3) (h : Fields N k) : HalfField N k i := fun j x => h j x.val
def upper (i : Fin 3) (h : Fields N k) : HalfField N k i :=
  fun j x => h j (isingTorusReflectSite i x.val)

def halfValue (h : HalfField N k i) (η : HalfConfig N k i) (j : Fin N) (x : Half k i) : ℝ :=
  (η x).val j + h j x

theorem continuous_halfValue (h : HalfField N k i) (j : Fin N) (x : Half k i) :
    Continuous fun η : HalfConfig N k i => halfValue h η j x :=
  ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) j).comp
    (continuous_subtypeVal.comp (continuous_apply x))).add continuous_const

theorem joined_component (h : Fields N k) (η ζ : HalfConfig N k i) (j : Fin N) :
    component (joinSpins N (halfEquiv k i) (η,ζ)) j + h j =
      isingTorusEmbedLower i (halfValue (lower i h) η j) +
      isingTorusEmbedUpper i (halfValue (upper i h) ζ j) := by
  funext x
  obtain ⟨u|u,rfl⟩ := (halfEquiv k i).surjective x
  · have he : halfEquiv k i (.inl u) = u.val := rfl
    rw [Pi.add_apply,component,joinSpins_left,he,Pi.add_apply,isingTorusEmbedLower,
      isingTorusEmbedUpper,dite_eq_left u.property,dite_eq_left u.property,add_zero]
    rfl
  · have he : halfEquiv k i (.inr u) = isingTorusReflectSite i u.val := rfl
    have hn : ¬ isingTorusInLowerHalf i (isingTorusReflectSite i u.val) :=
      fun h => (isingTorusReflectSite_not_lower_iff i _).mp h u.property
    have hu : (⟨isingTorusReflectSite i (isingTorusReflectSite i u.val),
        (isingTorusReflectSite_not_lower_iff i _).mpr hn⟩ : Half k i) = u :=
      Subtype.ext (isingTorusReflectSite_involutive _ _)
    rw [Pi.add_apply,component,joinSpins_right,he,Pi.add_apply,isingTorusEmbedLower,
      isingTorusEmbedUpper,dite_eq_right hn,dite_eq_right hn,zero_add,hu]
    rfl

theorem continuous_embedLower (h : HalfField N k i) (j : Fin N) (x : DyadicTorus k) :
    Continuous fun η => isingTorusEmbedLower i (halfValue h η j) x := by
  by_cases hx : isingTorusInLowerHalf i x
  · simp only [isingTorusEmbedLower,dite_eq_left hx]
    exact continuous_halfValue h j _
  · simp only [isingTorusEmbedLower,dite_eq_right hx]
    exact continuous_const

def halfWeight (β : ℝ) (h : HalfField N k i) : C(HalfConfig N k i,ℝ) := by
  refine ⟨fun η => ∏ j, isingTorusLowerHalfWeight i β (halfValue h η j),?_⟩
  refine continuous_finsetProd _ fun j _ => (continuous_const.mul ?_).rexp
  exact continuous_dirichlet (u := fun η => isingTorusEmbedLower i (halfValue h η j))
    (continuous_embedLower h j)

abbrev BoundaryIndex (N : ℕ+) (k : ℕ) := Fin N × IsingTorusDirectedEdge 3 k

def boundaryFeature (h : HalfField N k i) (q : BoundaryIndex N k) : C(HalfConfig N k i,ℝ) := by
  refine ⟨fun η => isingTorusBoundaryFeature i (halfValue h η q.1) q.2,?_⟩
  unfold isingTorusBoundaryFeature
  by_cases he : isingTorusInLowerHalf i q.2.1 ↔
      isingTorusInLowerHalf i (q.2.1 + isingTorusStep q.2.2)
  · simp only [ite_eq_left he]
    exact continuous_const
  · simp only [ite_eq_right he]
    exact (continuous_embedLower h q.1 _).sub (continuous_embedLower h q.1 _)

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
