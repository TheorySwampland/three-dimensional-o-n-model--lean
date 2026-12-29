module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.FiniteSquare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit

/-! A finite grid of records is a single list of tests. Every coordinate
is stable throughout a neighborhood away from its cutting level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology Classical
open Recovery.Block (Inside Generates)
open Recovery.Cell (Row read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
  {α ι : Type} {l : Filter ι} {j : ι → ℕ} {V : α → Set (Point 2)}
  {b : α → ℕ → Recovery.Cut} {O : Set (Point 2)} {Z : ι → Reading} {C : ℝ}

variable [Fintype α] {k : ℕ}

def slot (α : Type) [Fintype α] (k : ℕ) :=
  Fintype.equivFin (α × Fin k)

def tests (b : α → ℕ → Recovery.Cut) (k : ℕ)
    (i : Fin (Fintype.card (α × Fin k))) : SpinTest 2 :=
  let a := (slot α k).symm i
  (b a.1 a.2.val).test

def decideGrid (b : α → ℕ → Recovery.Cut) (k : ℕ)
    (x : Fin (Fintype.card (α × Fin k)) → ℝ) (i : α) (s : Fin k) :=
  decide (x (slot α k (i,s)) < (b i s.val).level)

theorem tests_inside (hv : ∀ i, V i ⊆ O) (hb : ∀ i, Generates (V i) Q (b i))
    (k : ℕ) (s : Fin (Fintype.card (α × Fin k))) : Inside O (tests b k s) :=
  let a := (slot α k).symm s
  ⟨((hb a.1).1 a.2.val).1.1,((hb a.1).1 a.2.val).1.2.trans (hv a.1)⟩

theorem decideGrid_apply (b : α → ℕ → Recovery.Cut) (k : ℕ) (ω : Field 2) :
    decideGrid b k (fun s => ω (tests b k s)) = fun i => read (b i) k ω := by
  funext i s
  simp [decideGrid,tests,Recovery.Cell.read,Recovery.bits]

theorem measurable_decideGrid (b : α → ℕ → Recovery.Cut) (k : ℕ) :
    Measurable (decideGrid b k) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  let f := fun y : Fin (Fintype.card (α × Fin k)) → ℝ => y (slot α k (i,s))
  have hf : Measurable f := measurable_pi_apply _
  have he : (fun x => decideGrid b k x i s) =
      fun x => if f x < (b i s.val).level then true else false := by
    funext x
    change decide (f x < _) = _
    split_ifs with hx <;> simp [hx]
  rw [he]
  exact Measurable.ite (measurableSet_lt hf measurable_const) measurable_const measurable_const

theorem stable_grid (hb : ∀ i, Generates (V i) Q (b i))
    (E : Set (α → Row k)) :
    ∀ᵐ ω ∂Q.toMeasure, ∀ᶠ y in 𝓝 (fun i => ω (tests b k i)),
      y ∈ decideGrid b k ⁻¹' E ↔ (fun i => ω (tests b k i)) ∈ decideGrid b k ⁻¹' E := by
  filter_upwards [ae_all_iff.mpr (fun i => Recovery.Block.Limit.weight_pos (hb i) k)] with ω hω
  let x := fun i => ω (tests b k i)
  have hbit (i : α) (s : Fin k) :
      ∀ᶠ y in 𝓝 x, decideGrid b k y i s = decideGrid b k x i s := by
    have hz : x (slot α k (i,s)) ≠ (b i s.val).level := by
      intro he
      have hw : ω (b i s.val).test = (b i s.val).level := by simpa [x,tests] using he
      exact (hω i).ne' (Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hw,sub_self,abs_zero]))
    have ht := (continuous_apply (slot α k (i,s))).tendsto x
    rcases hz.lt_or_gt with hl|hl
    · filter_upwards [ht.eventually_lt_const hl] with y hy
      simp [decideGrid,hl,hy]
    filter_upwards [ht.eventually_const_lt hl] with y hy
    simp [decideGrid,hl.not_gt,hy.not_gt]
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hbit i)] with y hy
  exact iff_of_eq (congrArg (· ∈ E) (show decideGrid b k y = decideGrid b k x from
    funext fun i => funext (hy i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
