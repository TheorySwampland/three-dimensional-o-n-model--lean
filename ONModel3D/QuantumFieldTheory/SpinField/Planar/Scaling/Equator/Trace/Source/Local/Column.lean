module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Coefficient

/-! Sum all auxiliary labels of a joint magnetic mask before
taking a second moment. In particular the first pinned position
of the reference pair is summed here, at no cost in volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Construction.Displacement (negative_mem)
open Selection.Observation.Estimate renaming weight → testWeight
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n M r : ℕ} {ι : Type*}
    {a : Spacing} {f : Fin n → RealTest} {C B : ℝ}
    {w : (Fin n → Site) → ℝ} {A : (Fin n → Site) → Site → ℝ}
    (D : Finset Site) (l : Fin n → Fin 2) (T : Finset ι) (W : Site → ι → Fin n → Site → ℝ)

def columns (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (i j : Fin 3) : Probe :=
  ∑ y ∈ box M, ∑ t ∈ T, column D (W y t) l ν i j y

theorem columns_eq
    (hp : ∀ y, (fun σ => ∑ t ∈ T, packet D (W y t) l σ) = piece D l A y)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (i j k d : Fin 3) :
    ((columns D l T W ν M i j).2 k d : Observable) =
      if d = j then strainTable D l A M i k else 0 := by
  funext σ
  by_cases hd : d = j
  · subst d
    simp only [columns, Prod.snd_sum, Finset.sum_apply, ContinuousMap.sum_apply, column,
      ite_true, strainTable, collect]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (∑ t ∈ T, move (-y) (strain D (W y t) l i k) σ) = _
    rw [← hp y]
    simp only [strain, difference, move, Function.comp_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  · simp [columns, column, hd, Prod.snd_sum, Finset.sum_apply]

theorem columns_bound
    (hν : IsFreeBoundaryState betaChi ν) (hc : Capacity ν f C) (hC : 0 ≤ C)
    (hw : ∀ x, |w x| ≤ |testWeight ν a f x|) (hB : 0 ≤ B)
    (hA : ∀ x, w x ≠ 0 → (∀ y, |A x y| ≤ B) ∧
      ∀ y ∉ box M, blur r (blur r (blur r (A x))) y = 0)
    (hp : ∀ y, (fun σ => ∑ t ∈ T, packet D (W y t) l σ) =
      piece D l (coefficient r w A) y)
    (i j v : Fin 3) :
    Probe.Bound ν (Difference.step v) (columnCost M r C B) (columns D l T W ν M i j) := by
  intro k d
  rw [Probe.entryShift, columns_eq D l T W hp]
  by_cases hd : d = j
  · rw [ite_eq_left hd]
    exact coefficient_bound D l hν hc hw hB hA i k (negative_mem v)
  rw [ite_eq_right hd]
  simpa [move, size] using columnCost_nonneg M r hC hB

theorem signed_bound
    (hν : IsFreeBoundaryState betaChi ν) (hc : Capacity ν f C) (hC : 0 ≤ C)
    (hw : ∀ x, |w x| ≤ |testWeight ν a f x|) (hB : 0 ≤ B)
    (hA : ∀ x, w x ≠ 0 → (∀ y, |A x y| ≤ B) ∧
      ∀ y ∉ box M, blur r (blur r (blur r (A x))) y = 0)
    (hp : ∀ y, (fun σ => ∑ t ∈ T, packet D (W y t) l σ) =
      piece D l (coefficient r w A) y)
    (i j v : Fin 3) :
    Probe.Bound ν (Difference.step v) (columnCost M r C B + columnCost M r C B)
      (∑ y ∈ box M, ∑ t ∈ T, signed D (W y t) l ν i j y) := by
  have he := columns_bound D l T W hν hc hC hw hB hA hp
  simp only [signed, Finset.sum_sub_distrib]
  exact (he i j v).sub (he j i v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
