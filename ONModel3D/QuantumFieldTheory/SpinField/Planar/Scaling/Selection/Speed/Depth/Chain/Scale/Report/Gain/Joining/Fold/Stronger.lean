module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! A phase correction costs a strictly positive amount of table
width. Record the readings in the stronger space and the equality
of each fixed degree with the measured table on late visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology Ring


variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {w : ℕ → ℝ} {x : ℕ → X} {b o : V}
    {E : V →L[ℝ] V} {p q : Family ℕ X V}

structure Stronger (l : Filter ℕ) (w : ℕ → ℝ) (x : ℕ → X) (E : V →L[ℝ] V) (b o : V)
    (p q : Family ℕ X V) : Prop where
  base : E b = o
  table : ∀ i, ∀ᶠ s in l, ∀ y, E (q s i y) = p s i y
  bounded : BoundedCoeff l q
  limit : Tendsto (fun n => origin (q n)) l (𝓝 b)
  adjacent : Move.Adjacent l w x q

theorem Stronger.pull {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : Family ℕ X Y} {H : V → Y}
    (h : Stronger l w x E b o p q) (hr : Evaluates l w p H r) :
    Evaluates l w q (H ∘ E) r := by
  refine ⟨hr.bounded,fun y hy => (hr.value y hy).trans (Agree.eq fun m => ?_)⟩
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have he := (eventually_all_finset (Finset.range (m+1))).mpr fun i _ => h.table i
  filter_upwards [ht.eventually he] with z hz
  simp only [Function.comp_apply,jet_eq_sum,map_sum]
  refine congrArg H (Finset.sum_congr rfl fun i hi => ?_)
  exact (hz i hi _).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
