module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pull

/-! Determine the insertion coefficients of the motor in the analytic chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Filter
open scoped Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable ι N r o V) (u : Wide)

theorem solution_rates :
    s.equation.solution ∘ s.rates u =ᶠ[𝓝 (F.slice o u.width)] (s.equationAt u).solution := by
  have ht := (s.rates_analytic u).continuousAt.tendsto
  rw [s.rates_base] at ht
  refine solution_unique (s.equationAt u)
    ((s.equation.analytic.comp_of_eq (s.rates_analytic u) (s.rates_base u)).continuousAt) ?_ (ht.eventually s.equation.satisfies)
  rw [Function.comp_apply,s.rates_base]
  exact s.equation.at_base

theorem unknown_form :
    ∀ᶠ y in 𝓝 (F.slice o u.width), ∀ i j,
      s.unknown.form (value F.cost F.period_pos (F.put o u.width y) u.width) (.inl (i,j)) =
        entry i j ((s.equationAt u).solution y).2.1 := by
  filter_upwards [s.rates_form u,solution_rates s u] with y hr hs i j
  rw [Function.comp_apply,hr] at hs
  unfold Frame.Solvable.unknown
  erw [Symbol.through_form]
  exact congrArg (Frame.unknownEntry (.inl (i,j))) hs

variable {s} {S : (ι → ℝ) →L[ℝ] κ → ℝ} (hS : s.spread = Frame.array S)

include hS in
theorem column_form :
    ∀ᶠ y in 𝓝 (F.slice o u.width), ∀ i j,
      s.column.form (value F.cost F.period_pos (F.put o u.width y) u.width) (i,j) =
        Change.lift s u S y (Pi.single j 1) i := by
  filter_upwards [Slot.sampled_entry u s.twin rfl,unknown_form s u] with y hd he i j
  let W := value F.cost F.period_pos (F.put o u.width y) u.width
  change (∑ k, s.twin.form W (i,k) * ∑ l, s.spread (k,l) *
    s.unknown.form W (.inl (l,j))) = _
  rw [← Change.concrete_entry,Change.lift,entry_comp,hS]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Change.dual,entry_matrix,entry_comp]
  refine congrArg₂ (· * ·) (hd (i,k)).symm ?_
  exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (he l j)

include hS in
theorem charge_form :
    ∀ᶠ y in 𝓝 (F.slice o u.width), ∀ k j,
      (F.charge s.column rfl).form (value F.cost F.period_pos (F.put o u.width y) u.width) (k,j) =
        ∑ i, Change.lift s u S y (Pi.single j 1) i * F.ends.right i k := by
  filter_upwards [column_form u hS] with y hc k j
  exact Finset.sum_congr rfl fun i _ => congrArg (· * F.ends.right i k) (hc i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
