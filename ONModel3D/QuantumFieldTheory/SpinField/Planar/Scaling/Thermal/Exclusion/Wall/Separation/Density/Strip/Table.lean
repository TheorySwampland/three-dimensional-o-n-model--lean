module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Leg

/-! Resolution of any exterior component product into products
with strictly separate time intervals at each finite resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

open Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within)
open Bridge.Outward (word)
open Collision (HasProducts)

variable {O : Set (Point 2)} {A : Block} {w : ℝ} {Q : FieldLaw 2}

def Timed (e : Fin 3) (a w : ℝ) (A : Block) : Prop :=
  ∃ s t : Fin A.n → ℝ,
    (∀ i, ∀ x ∈ tsupport ⇑(A.f i), x e ∈ Set.Icc (s i) (t i)) ∧
    (∀ i, a ∉ Set.Icc (s i) (t i) ∧ a+w ∉ Set.Icc (s i) (t i)) ∧
    Pairwise fun i j => Disjoint (Set.Icc (s i) (t i)) (Set.Icc (s j) (t j))

variable (e : Fin 3) (a w : ℝ) (n : ℕ) (hA : Within O A)

def filtered : Block :=
  ⟨A.n,A.l,fun i => cut (period A.n) w a (phase i) e n (A.f i) (hA i).1⟩

def cell (v : Fin A.n → ℕ) : Block :=
  ⟨A.n,A.l,fun i => piece i w a e n (v i) (A.f i) (hA i).1⟩

theorem filtered_within : Within O (filtered e a w n hA) :=
  fun i => ⟨cut_compact _ _ _ _ _ _ (hA i).1,
    (cut_support _ _ _ _ _ _ (hA i).1).trans (hA i).2⟩

theorem cell_within (v : Fin A.n → ℕ) : Within O (cell e a w n hA v) := by
  intro i
  have hu := piece_support i w a e n (v i) (hA i).1
  exact ⟨(hA i).1.isCompact.of_isClosed_subset (isClosed_tsupport _) hu,hu.trans (hA i).2⟩

theorem timed (v : Fin A.n → ℕ) (hw : 0 < w) : Timed e a w (cell e a w n hA v) := by
  let q := speed (period A.n) w n
  refine ⟨fun i => start a q (track i n (v i)),fun i => stop a q (track i n (v i)),
    fun i => piece_time i hw a e n (v i) (hA i).1,fun i => avoids a hw i n (v i),?_⟩
  exact fun _ _ hij => intervals a (speed_pos (period_pos _) hw _)
    (track_apart hij n _ _)

def cells (A : Block) (n : ℕ) := Fintype.piFinset (fun _ : Fin A.n => times n)

theorem filtered_sum (ω : Field 2) :
    word (filtered e a w n hA) ω = ∑ v ∈ cells A n, word (cell e a w n hA v) ω := by
  let G (i : Fin A.n) (j : ℕ) :=
    ω (componentTest (A.l i) (piece i w a e n j (A.f i) (hA i).1))
  have he (i : Fin A.n) : ω ((filtered e a w n hA).tests i) = ∑ j ∈ times n, G i j := by
    change ω (componentTest (A.l i) (cut (period A.n) w a (phase i) e n (A.f i) (hA i).1)) = _
    rw [split]
    unfold G
    rw [← map_sum]
    exact congrArg ω (map_sum (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (A.l i) (1:ℝ) : SpinSpace 2)))
      (fun j => piece i w a e n j (A.f i) (hA i).1) (times n))
  exact (Finset.prod_congr rfl fun i _ => he i).trans (Finset.prod_univ_sum _ G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
