module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Place

/-! Two compact windows for magnetic dipoles. In the doubled domain,
only collisions between points in the same window need to be removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {s : ℝ}

abbrev Location := Point 2 × Point 2

def two (p : Location) : Config 2 2 := ![p.1,p.2]

def four (u : Location × Location) : Config 2 4 := ![u.1.1,u.1.2,u.2.1,u.2.2]

def Apart (u : Location × Location) := u.1.1 ≠ u.2.1 ∧ u.1.2 ≠ u.2.2

structure Window (s : ℝ) where
  left : Set (Point 2)
  right : Set (Point 2)
  compact_left : IsCompact left
  compact_right : IsCompact right
  valid : ∀ x ∈ left, ∀ y ∈ right, Place s ![x,y]

namespace Window

variable (W : Window s) {p : Location} {u : Location × Location}

def site := W.left ×ˢ W.right

def square := W.site ×ˢ W.site

theorem site_compact : IsCompact W.site := W.compact_left.prod W.compact_right

theorem square_compact : IsCompact W.square := W.site_compact.prod W.site_compact

theorem pair (h : p ∈ W.site) : Place s (two p) := W.valid _ h.1 _ h.2

theorem separated {x y : Point 2} (hx : x ∈ W.left) (hy : y ∈ W.right) : x ≠ y :=
  Matrix.injective_pair_iff_ne.mp (W.valid x hx y hy).good.1

theorem quad (h : u ∈ W.square) (ha : Apart u) : Place s (four u) := by
  have hp := W.pair h.1
  have hq := W.pair h.2
  have he : four u = Fin.append (two u.1) (two u.2) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  have valid (i : Fin (2+2)) :
      let z := Fin.append (two u.1) (two u.2) i
      z ≠ 0 ∧ radius z < 1 ∧ 2*s ≤ radius z ∧ radius z ≤ 1/2 := by
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨hp.good.2.1 i,hp.good.2.2 i,hp.lower i,hp.upper i⟩
    | right i =>
      rw [Fin.append_right]
      exact ⟨hq.good.2.1 i,hq.good.2.2 i,hq.lower i,hq.upper i⟩
  refine ⟨⟨Fin.append_injective_iff.mpr ⟨hp.good.1,hq.good.1,?_⟩,
    fun i => (valid i).1,fun i => (valid i).2.1⟩,hp.pos,hp.small,
    fun i => (valid i).2.2.1,fun i => (valid i).2.2.2⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha.1
  · exact W.separated h.1.1 h.2.2
  · exact (W.separated h.2.1 h.1.2).symm
  exact ha.2

end Window

theorem continuous_two : Continuous two := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  exact continuous_snd

theorem continuous_four : Continuous four := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.fst
  · exact continuous_fst.snd
  · exact continuous_snd.fst
  exact continuous_snd.snd

theorem open_apart : IsOpen {u | Apart u} :=
  (isOpen_ne_fun continuous_fst.fst continuous_snd.fst).inter
    (isOpen_ne_fun continuous_fst.snd continuous_snd.snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
