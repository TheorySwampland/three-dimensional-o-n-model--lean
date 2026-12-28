module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product

/-!
# Two separated insertions when one has vanishing prediction

Choose the common prediction radius as a small fixed fraction of
the mesh scale. It only needs to be small compared to the distance
of the limiting points. Both supports may vary along the sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

open Construction.Response (mesh mesh_val)

variable {n : ℕ → ℕ} {U V : PointSource n} {x y : ℕ → Site} {v w : Point 2}

def mixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Observable) (x y : Site) : ℝ :=
  ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * Y (QFTInfra.Lattice.MaximalCorrelation.translate y σ) ∂ν.toMeasure

theorem mixed_bound {x y : Site} {Y : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (ht : 0 < t)
    (hw : ∀ z : Fin 2 → Site, Apart z t → WallBound ν z t C)
    (hsep : 16 * (t : ℝ) < dist x y)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : DependsOn X (box t : Set Site)) (hy : DependsOn Y (box t : Set Site)) :
    |mixed ν X Y x y| ≤ C * (prediction X t * prediction Y t) := by
  have ha : Apart ![x, y] t := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep
    · exact (dist_comm x y) ▸ hsep
    · exact (hij rfl).elim
  have hb : ∀ i, IsBoundedObservable (![X, Y] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have hs : ∀ i, DependsOn (![X, Y] i) (box t : Set Site) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  simpa only [mixed, boxWord, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using!
    (hw _ ha).estimate hν ht ha hb hs

theorem mixed_separated (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 v))
    (hy : Tendsto (fun j => position (mesh (n j)) (y j)) atTop (𝓝 w)) (hvw : v ≠ w) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      16 * (⌊u * n j⌋₊ : ℝ) < dist (x j) (y j) := by
  have ht : Tendsto (fun u : ℝ => 16 * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using!
      (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul 16
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (dist_pos.mpr hvw)] with u hu hd
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (hx.dist hy).eventually_const_lt hd] with j hj he
  have h := he.trans_le (dist_position_le _ _ _)
  rw [mesh_val hj, ← div_eq_inv_mul, lt_div_iff₀ (show 0 < (n j : ℝ) from
    Nat.cast_pos.mpr hj), mul_assoc] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg (le_of_lt hu) (Nat.cast_nonneg _))) (by norm_num)) h

theorem mixed_zero (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 v))
    (hy : Tendsto (fun j => position (mesh (n j)) (y j)) atTop (𝓝 w)) (hvw : v ≠ w)
    (hU : ∀ u : ℝ, 0 < u → Tendsto (fun j => prediction (U.X j) ⌊u * n j⌋₊) atTop (𝓝 0))
    (hV : V.Degree p) :
    Tendsto (fun j => mixed ν (U.X j) (V.X j) (x j) (y j)) atTop (𝓝 0) := by
  obtain ⟨A, _, ha⟩ := hV
  obtain ⟨C, hC, hc⟩ := hw 2
  obtain ⟨u, hu, hd, he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((mixed_separated hn hx hy hvw).and ha)).exists
  have ht := ((hU u hu).mul_const (A * u ^ (-p))).const_mul C
  rw [zero_mul, mul_zero] at ht
  have hg := fraction_grows hn hu
  refine Metric.tendsto_nhds.mpr fun d hd' => ?_
  filter_upwards [ht.eventually_lt_const hd', hg.eventually hc,
    hg.eventually (eventually_gt_atTop 0), hd, he, U.support_fraction hu,
    V.support_fraction hu] with j hj hcmp hj' hs hv hr hr'
  rw [Real.dist_eq, sub_zero]
  exact (mixed_bound hν hj' hcmp hs (U.bounded j) (V.bounded j)
    (dependsOn_box_mono hr (U.support j)) (dependsOn_box_mono hr' (V.support j))).trans_lt
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (prediction_nonneg _ _))
        hC.le).trans_lt hj)


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
