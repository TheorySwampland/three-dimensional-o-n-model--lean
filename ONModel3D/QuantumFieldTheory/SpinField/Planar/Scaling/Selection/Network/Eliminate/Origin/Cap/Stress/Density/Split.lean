module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Cover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Expand the monomial by the partition. Terms with sufficiently distant
centers have pairwise disjoint closed supports. The remaining terms give
an exact expression for the approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover

open Critical QFTInfra.Foundation Metric Set
open Stress.Multiple.Expansion.Window (Block)
open scoped Classical

variable {k n : ℕ} (P : Cover k) {b : Block}

abbrev Label (n : ℕ) := Fin n → ↥P.center

def Apart (v : P.Label n) : Prop :=
  ∀ i j, i ≠ j → 2 * width k ≤ dist (v i).val (v j).val

def kept (n : ℕ) : Finset (P.Label n) := Finset.univ.filter P.Apart

def lost (n : ℕ) : Finset (P.Label n) := Finset.univ.filter fun v => ¬P.Apart v

def resolve (v : P.Label n) (f : Fin n → RealTest) : Fin n → RealTest :=
  fun i => P.piece (v i) (f i)

theorem resolve_compact (v : P.Label n) {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (i) : HasCompactSupport ⇑(P.resolve v f i) :=
  P.piece_compact (v i) (hf i)

def term (b : Block) (v : P.Label b.n) : Block := ⟨b.n,b.l,P.resolve v b.f⟩

theorem term_compact (hb : b.compact) (v : P.Label b.n) : (P.term b v).compact :=
  P.resolve_compact v hb

theorem term_support (hb : b.compact) (v : P.Label b.n) (i : Fin b.n) :
    tsupport ⇑((P.term b v).f i) ⊆ tsupport ⇑(b.f i) :=
  fun _ hx => (P.piece_support (v i) (hb i) hx).1

theorem term_apart (hb : b.compact) {v : P.Label b.n} (hv : v ∈ P.kept b.n)
    (i j : Fin b.n) (hij : i ≠ j) :
    Disjoint (tsupport ⇑((P.term b v).f i)) (tsupport ⇑((P.term b v).f j)) := by
  refine disjoint_left.mpr fun x h₁ h₂ => ?_
  have hi := mem_ball.mp (P.piece_support (v i) (hb i) h₁).2
  have hj := mem_ball.mp (P.piece_support (v j) (hb j) h₂).2
  have hd := (Finset.mem_filter.mp hv).2 i j hij
  rw [dist_comm] at hi
  linarith only [hi,hj,hd,dist_triangle (v i).val x (v j).val]

theorem expansion (hb : b.compact) (hp : P.Fills b) (φ : Field 2) :
    b.value φ = ∑ v : P.Label b.n, (P.term b v).value φ := by
  let F (j : Fin b.n) (i : ↥P.center) := φ (componentTest (b.l j) (P.piece i (b.f j)))
  have he (j : Fin b.n) : φ (b.tests j) = ∑ i, F j i := by
    change φ (componentTest (b.l j) (b.f j)) = _
    conv_lhs => rw [← P.piece_sum hb hp j]
    unfold F
    rw [← map_sum]
    exact congrArg φ (map_sum (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (b.l j) (1:ℝ) : SpinSpace 2)))
      (fun i => P.piece i (b.f j)) Finset.univ)
  exact (Finset.prod_congr rfl fun j _ => he j).trans (Fintype.prod_sum F)

theorem value_remainder (hb : b.compact) (hp : P.Fills b) (φ : Field 2) :
    b.value φ - (∑ v ∈ P.kept b.n, (P.term b v).value φ) =
      ∑ v ∈ P.lost b.n, (P.term b v).value φ := by
  rw [P.expansion hb hp,← Finset.sum_filter_add_sum_filter_not _ P.Apart]
  exact add_sub_cancel_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density.Cover
end
