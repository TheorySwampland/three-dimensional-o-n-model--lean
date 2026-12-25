module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Torus

/-! The passage from the dyadic tori to a boundary state. A boundary state is the
only stationary Gibbs state, hence the limit of the periodic states. A finite window
is pushed forward to the torus, and every table of windows is the limit of the
finite tables of the module `Product`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory Filter
open scoped Topology ComplexConjugate
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- The dyadic periodic states tend to a boundary state. -/
theorem tendsto_state (h : Threshold.BoundaryState β ν) :
    Tendsto (fun k => torusState N β (dyadicProjection k)) atTop (𝓝 ν) :=
  tendsto_torus_of_stationary_unique h.unique tendsto_const_nhds eventually_injOn_dyadic

theorem tendsto_observe (h : Threshold.BoundaryState β ν) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) :
    Tendsto (fun k => ∫ σ, F σ ∂(torusState N β (dyadicProjection k)).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂ν.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_state h)
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

theorem continuous_window (i j : Fin N) (w : Window) : Continuous (window i j w) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    ((continuous_coord i j).comp (continuous_apply x))

theorem continuous_spread (i j : Fin N) (P M : Multiset Window) : Continuous (spread i j P M) :=
  (Product.continuous_multiset P fun w => continuous_window i j w).mul
    (Product.continuous_multiset M fun w => Complex.continuous_conj.comp (continuous_window i j w))

theorem windowed_re (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P M : Multiset Window) :
    windowed i j ν P M = ∫ σ, (spread i j P M σ).re ∂ν.toMeasure := by
  have h := integral_re ((continuous_spread i j P M).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _))
  exact h.symm

theorem tendsto_windowed (h : Threshold.BoundaryState β ν) (P M : Multiset Window) :
    Tendsto (fun k => windowed i j (torusState N β (dyadicProjection k)) P M) atTop
      (𝓝 (windowed i j ν P M)) := by
  simp only [windowed_re]
  exact tendsto_observe h (Complex.continuous_re.comp (continuous_spread i j P M))

/-- The image of a window on a quotient. -/
def push (p : Site →+ T) (w : Window) (t : T) : ℝ := w.sum fun x a => if p x = t then a else 0

omit [Fintype T] in
theorem push_nonneg (p : Site →+ T) {w : Window} (hw : 0 ≤ w) : 0 ≤ push p w :=
  fun _ => Finset.sum_nonneg fun x _ => ite_nonneg (hw x) le_rfl

omit [Fintype T] in
@[simp] theorem push_unit (p : Site →+ T) (x : Site) : push p (unit x) = Pi.single (p x) 1 := by
  funext t
  simp [push, unit, Pi.single_apply, eq_comm]

theorem value_push (p : Site →+ T) (w : Window) (η : PeriodicConfig N T) :
    Product.value i j (push p w) η = window i j w (extendPeriod p η) := by
  simp only [Product.value, push, window, Finsupp.sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _) fun t _ ht => by
    rw [ite_eq_right ht.symm, Complex.ofReal_zero, zero_mul]]
  rw [ite_eq_left rfl]
  rfl

theorem labels_push (p : Site →+ T) (P M : Multiset Window) (η : PeriodicConfig N T) :
    Product.labels i j (P.map (push p)) (M.map (push p)) η =
      spread i j P M (extendPeriod p η) := by
  simp only [Product.labels, spread, Multiset.map_map, Function.comp_def, value_push]

/-- The table of a periodic state is a table on the finite torus. -/
theorem windowed_torus (β : ℝ) (p : Site →+ T) (P M : Multiset Window) :
    windowed i j (torusState N β p) P M =
      Product.table Prod.fst (torusTarget p) (fun _ => β) i j (P.map (push p)) (M.map (push p)) := by
  rw [windowed_re, torusState, integral_periodLaw p _
    (F := fun σ => (spread i j P M σ).re)
    (Complex.continuous_re.comp (continuous_spread i j P M)), integral_torusLaw, Product.table]
  simp only [LeeYang.mean, LeeYang.partition, LayerBridge.Capacity.exchange_eq_torus, labels_push]
  rfl

/-- Finite tables of pushed windows tend to the table of the boundary state. -/
theorem tendsto_table (h : Threshold.BoundaryState β ν) (P M : Multiset Window) :
    Tendsto (fun k => Product.table Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (P.map (push (dyadicProjection k))) (M.map (push (dyadicProjection k)))) atTop
      (𝓝 (windowed i j ν P M)) := by
  simpa only [windowed_torus] using tendsto_windowed (i := i) (j := j) h P M

/-- The same limit for tables of sites. -/
theorem tendsto_site (h : Threshold.BoundaryState β ν) (P M : Multiset Site) :
    Tendsto (fun k => Product.table Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (P.map fun x => Pi.single (dyadicProjection k x) 1)
      (M.map fun x => Pi.single (dyadicProjection k x) 1)) atTop
      (𝓝 (Growth.table i j ν P M)) := by
  simpa only [Multiset.map_map, Function.comp_def, push_unit, windowed_unit] using
    tendsto_table (i := i) (j := j) h (P.map unit) (M.map unit)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
