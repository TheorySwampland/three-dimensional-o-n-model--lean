module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Limits of mixed words with independent pairs

All pairs are replaced at once at a common physical radius. Reflection
of the products then controls every position difference, so the limits of
the values determine the limits of all differences.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {G : Mixed}
    {Δ : ℝ} {a : ℕ → Spacing} {n : ℕ} {l : Fin n → Slot} {v : Fin n → Point 2}
    {x : ℕ → Fin n → Site} {y : Config 2 n}

theorem word_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) (b : Spacing) (l : Fin n → Slot) (x : Fin n → Site) :
    latticeCorrelation ν (observable ν z k) b l x =
      Transfer.productWord ν (fun i => origin ν z b k (l i)) x := by
  simp only [latticeCorrelation, Transfer.productWord, observable_origin]
  rfl

/-- The limit of an insertion with a prescribed vector for the current. -/
def fixed (z : Spacing → Spacing) (b : Spacing) : Slot → Point 2 → Observable
  | .inl i, _ => (z b).val • fun σ : SpinConfiguration 2 => (σ 0).val i
  | .inr _, v => (b.val⁻¹ ^ 2) • directed v

theorem fixed_eq (z : Spacing → Spacing) (b : Spacing) (l : Slot) (v : Point 2) (x : Site)
    (σ : SpinConfiguration 2) :
    Current.observable z b (frozen l v) x σ =
      fixed z b l v (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  cases l with
  | inl i =>
    simp [Current.observable, frozen, spin, fixed, spinValue,
      QFTInfra.Lattice.MaximalCorrelation.translate, Pi.single_apply]
  | inr c => exact current_origin z b v x σ

theorem fixed_bounded (z : Spacing → Spacing) (b : Spacing) (l : Slot) (v : Point 2) :
    IsBoundedObservable (fixed z b l v) := by
  cases l with
  | inl i => exact (coordinate_bounded 0 i).smul _
  | inr c => exact (directed_bounded v).smul _

theorem fixed_local (z : Spacing → Spacing) (b : Spacing) (l : Slot) (v : Point 2) :
    DependsOn (fixed z b l v) (box 1 : Set Site) := by
  intro σ τ h
  cases l with
  | inl i => simp only [fixed, Pi.smul_apply, h 0 (zero_mem_box _)]
  | inr c => simp only [fixed, Pi.smul_apply, directed_local v h]

theorem cell_position (b : Spacing) (x : Site) : Scaling.Collision.cell b (position b x) = x := by
  funext i
  simp only [Scaling.Collision.cell, position, mul_div_cancel_left₀ _ b.property.ne',
    Int.floor_intCast]

/-- The given limit of the bond words, read along moving centers. -/
theorem lattice_limit {F : LatticeObservable Label} (hs : HasLatticeCorrelations ν F G)
    (hG : ∀ u, ContinuousOn (G n u) {y | Function.Injective y}) (ha : Vanishing a)
    (u : Fin n → Label) (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => latticeCorrelation ν F (a k) u (x k)) atTop (𝓝 (G n u y)) := by
  obtain ⟨A, hA, hm, hu⟩ := exists_compact_subset (isOpen_injective_config n) hy
  have hc := ((hG u).continuousAt ((isOpen_injective_config n).mem_nhds hy)).tendsto.comp hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha).eventually
    (Metric.tendstoUniformlyOn_iff.mp (hs n u [] A hA fun _ h => hu h) (ε / 2) (half_pos hε))
  have h₂ := Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)
  have h₃ := hx.eventually (mem_interior_iff_mem_nhds.mp hm)
  filter_upwards [h₁, h₂, h₃] with k h h' hmem
  have hh := h _ hmem
  have hcell : Scaling.Collision.cell (a k) ∘ (position (a k) ∘ x k) = x k :=
    funext fun i => cell_position (a k) (x k i)
  simp only [forwardDifferences, partialDerivatives, List.foldr_nil, hcell] at hh
  calc
    _ ≤ dist (latticeCorrelation ν F (a k) u (x k)) (G n u (position (a k) ∘ x k)) +
        dist (G n u (position (a k) ∘ x k)) (G n u y) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((dist_comm _ _).trans_lt hh) h'
    _ = ε := add_halves ε

/-- Values of a mixed word when the direction of each pair converges. -/
theorem value_limit (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hB : BoundedPrediction) (hz : SpinPrediction z) (hr : Replaces ν)
    (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hG : ∀ u, ContinuousOn (G n u) {y | Function.Injective y}) (ha : Vanishing a)
    (hl : ∀ i c, l i = .inr c → c.Fits a)
    (hv : ∀ i, Tendsto (fun k => pole k (l i)) atTop (𝓝 (v i))) (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => Transfer.productWord ν (fun i => origin ν z (a k) k (l i)) (x k)) atTop
      (𝓝 (G n (fun i => frozen (l i) (v i)) y)) := by
  obtain ⟨ρ, hρ, p, C, _, hp, hb⟩ :=
    boxComparison hν (wall_of_twist hν ht) ha n x y hy hx
  have hone := (tendsto_radius_steps ha hρ hp).eventually_ge_atTop 1
  refine Replacement.transfer (x := x) (p := p) (C := C)
    (X := fun k i => origin ν z (a k) k (l i)) (Y := fun k i => fixed z (a k) (l i) (v i)) hb
    (fun k i => origin_bounded ν z (a k) k (l i)) (fun k i => fixed_bounded z (a k) (l i) (v i))
    (eventually_all.mpr fun i => origin_supported ν z ha hρ hp (hl i))
    (hone.mono fun k hk i => (fixed_local z (a k) (l i) (v i)).mono
      (Finset.coe_subset.mpr (Cut.box_subset hk))) (fun i => ?_) (fun i => ?_) ?_
  · cases h : l i with
    | inl j =>
      obtain ⟨E, _, he⟩ := hz a p ρ ha hρ hp
      exact ⟨E, he.mono fun k hk => hk j⟩
    | inr c => exact directed_eventually_bounded hB hρ hp (v i)
  · cases h : l i with
    | inl j =>
      simp only [origin, fixed, sub_self, prediction_zero]
      exact tendsto_const_nhds
    | inr c =>
      refine slot_error hr hB hρ hp (hl i c h) ?_
      simpa only [h, pole] using hv i
  · refine (lattice_limit hs hG ha (fun i => frozen (l i) (v i)) hy hx).congr fun k => ?_
    simp only [latticeCorrelation, fixed_eq, boxWord]

/-- Uniform charts for all words, with no convergence of the directions. -/
theorem word_charts (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hB : BoundedPrediction) (hz : SpinPrediction z) (hr : Replaces ν) (ha : Vanishing a)
    (hl : ∀ i c, l i = .inr c → c.Fits a) :
    Difference.HasCharts a
      (fun k => Transfer.productWord ν (fun i => origin ν z (a k) k (l i))) := by
  have hsq : Transfer.SquareBound ν a (fun k i => origin ν z (a k) k (l i)) := by
    refine Transfer.squareBound_of_wall hν (wall_of_twist hν ht) ha
      (fun k i => origin_bounded ν z (a k) k (l i))
      (fun hρ hp => eventually_all.mpr fun i => origin_supported ν z ha hρ hp (hl i)) ?_
    intro ρ p hρ hp i
    cases h : l i with
    | inl j =>
      obtain ⟨E, hE, he⟩ := hz a p ρ ha hρ hp
      exact ⟨E, hE, he.mono fun k hk => hk j⟩
    | inr c => exact probe_bounded hr hB z hρ hp (hl i c h)
  refine (hsq.cutFamily (Threshold.reflected hν).1 ha
    (fun k i => origin_bounded ν z (a k) k (l i)) (r := fun k => ∑ i, wide k (l i)) ?_
    (fun k i => (origin_local ν z (a k) k (l i)).mono (Finset.coe_subset.mpr
      (Cut.box_subset (Finset.single_le_sum (f := fun i => wide k (l i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))).hasCharts ha
  have h : Tendsto (fun k => ∑ i, (a k).val * (wide k (l i) : ℝ)) atTop
      (𝓝 (∑ _i : Fin n, (0 : ℝ))) := tendsto_finsetSum _ fun i _ => wide_zero ha (hl i)
  simpa only [Finset.sum_const_zero, Nat.cast_sum, Finset.mul_sum] using h

/-- All differences of a word whose directions converge. -/
theorem converges (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hB : BoundedPrediction) (hz : SpinPrediction z) (hr : Replaces ν)
    (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (ha : Vanishing a)
    (hl : ∀ i c, l i = .inr c → c.Fits a)
    (hv : ∀ i, Tendsto (fun k => pole k (l i)) atTop (𝓝 (v i))) (D : List (Fin n × Fin 3)) :
    Difference.Converges a
      (fun k => Transfer.productWord ν (fun i => origin ν z (a k) k (l i))) D 1
      (partialDerivatives D (G n fun i => frozen (l i) (v i))) := by
  refine Difference.Converges.all (fun x y hy hx => ?_) ha (hG.correlations.smooth n _)
    (fun p D => (word_charts hν ht hB hz hr ha hl).locallyBounded ha _) D
  rw [one_mul]
  exact value_limit hν ht hB hz hr hs (fun u => (hG.correlations.smooth n u).continuousOn)
    ha hl hv hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
