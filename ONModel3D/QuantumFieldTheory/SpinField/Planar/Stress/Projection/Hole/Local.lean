module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import MaximalCorrelation.Definition
import MaximalCorrelation.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Maximal correlation of predictions on two walls

The two box radii may be unrelated. Each resampling preserves its
own expectation and its product with the other wall reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

open Critical ProbabilityTheory
open QFTInfra.Lattice.MaximalCorrelation (translate)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 maximal_correlation_bound_explicit)

variable {X Y : Observable} {L M : ℝ}

theorem local_box (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hs : DependsOn X (box s : Set Site)) (x : Site) :
    IsLocalL2 ν.toMeasure (Metric.closedBall x s) (fun σ => X (translate x σ)) := by
  obtain ⟨hm, C, hC⟩ := hX.translate x
  refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C (.of_forall ?_), ?_⟩
  · intro σ
    simpa only [Real.norm_eq_abs] using hC σ
  · intro σ τ he
    refine hs fun z hz => he (x+z) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_box_norm.mp hz

private theorem variance_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hX : MemLp X 2 ν.toMeasure) (hL : ∀ σ, |X σ| ≤ L) :
    variance X ν.toMeasure ≤ L^2 := by
  refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
  have hi : Integrable (fun σ => X σ ^ 2) ν.toMeasure := hX.integrable_sq
  have hh := integral_mono hi (integrable_const (L^2)) fun σ =>
    (sq_abs (X σ)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hL σ) 2)
  simpa only [Pi.pow_apply, integral_const, probReal_univ, one_smul] using hh

theorem pair_covariance (hν : IsFreeBoundaryState betaChi ν)
    (hd : 4 * (1 + (max s r : ℝ)) ≤ dist x y)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box s : Set Site))
    (hY : IsBoundedObservable Y) (hr : DependsOn Y (box r : Set Site))
    (hL : ∀ σ, |X σ| ≤ L) (hM : ∀ σ, |Y σ| ≤ M) :
    |(∫ σ, X (translate x σ) * Y (QFTInfra.Lattice.MaximalCorrelation.translate y σ) ∂ν.toMeasure) -
       (∫ σ, X σ ∂ν.toMeasure) * (∫ σ, Y σ ∂ν.toMeasure)| ≤
      300 * Real.sqrt ((1 + (s : ℝ)) * (1 + (r : ℝ))) / dist x y * (L*M) := by
  have hx := local_box ν hX hs x
  have hy := local_box ν hY hr y
  have h := maximal_correlation_bound_explicit (Spin 2) ν.toMeasure
    (Threshold.reflected hν).1 x y s r hd _ _ hx hy
  rw [covariance_eq_sub hx.memLp hy.memLp] at h
  simp only [Pi.mul_apply, integral_translate hν x hX.1, integral_translate hν y hY.1] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hl := variance_bound (ν := ν) hx.memLp (fun _ => hL _)
  have hm := variance_bound (ν := ν) hy.memLp (fun _ => hM _)
  have h0 := (abs_nonneg _).trans (hL (exterior 0))
  have h1 := (abs_nonneg _).trans (hM (exterior 0))
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg h0 h1, by
    rw [mul_pow]
    exact mul_le_mul hl hm (variance_nonneg _ _) (sq_nonneg _)⟩

private theorem spectator (hd : (s : ℝ) + (r : ℝ) < dist x y)
    (hr : DependsOn Y (box r : Set Site)) :
    DependsOn (fun σ => Y (QFTInfra.Lattice.MaximalCorrelation.translate y σ)) {w | w - x ∉ box (s-1)} := by
  intro σ τ h
  refine hr fun w hw => h (y+w) (fun hh => ?_)
  have h1 := norm_sub_le (y + w - x) w
  rw [show y+w-x-w = y-x by abel, ← dist_eq_norm, dist_comm] at h1
  exact hd.not_ge (h1.trans (add_le_add
    (mem_box_norm.mp (Cut.box_subset (Nat.sub_le s 1) hh)) (mem_box_norm.mp hw)))

private theorem wall_mean (hν : IsFreeBoundaryState betaChi ν) (s : ℕ)
    (hX : IsBoundedObservable X) :
    (∫ σ, gibbsAverage (box (s-1)) X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hb : IsBoundedObservable (fun _ => 1) := .of_continuous continuous_const
  have he : DependsOn (fun _ : SpinConfiguration 2 => (1 : ℝ)) {u | u - 0 ∉ box (s-1)} :=
    fun _ _ _ => rfl
  simpa only [mul_one, integral_translate hν 0 hX.1,
    integral_translate hν 0 (hX.gibbsAverage (box (s-1))).1] using
    (integral_wall_mul hν 0 hX hb he).symm

private theorem wall_box (hs : 0 < s) (hX : IsBoundedObservable X)
    (hd : DependsOn X (box s : Set Site)) :
    DependsOn (gibbsAverage (box (s-1)) X) (box s : Set Site) :=
  (wall_dependsOn hs hX.1 hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)

set_option maxHeartbeats 500000 in
theorem wall_covariance (hν : IsFreeBoundaryState betaChi ν)
    (hs : 0 < s) (hr : 0 < r) (hd : 4 * (1 + (max s r : ℝ)) ≤ dist x y)
    (hX : IsBoundedObservable X) (hsX : DependsOn X (box s : Set Site))
    (hY : IsBoundedObservable Y) (hrY : DependsOn Y (box r : Set Site))
    (hL : ∀ σ, |gibbsAverage (box (s-1)) X σ| ≤ L)
    (hM : ∀ σ, |gibbsAverage (box (r-1)) Y σ| ≤ M) :
    |(∫ σ, X (translate x σ) * Y (QFTInfra.Lattice.MaximalCorrelation.translate y σ) ∂ν.toMeasure) -
       (∫ σ, X σ ∂ν.toMeasure) * (∫ σ, Y σ ∂ν.toMeasure)| ≤
      300 * Real.sqrt ((1 + (s : ℝ)) * (1 + (r : ℝ))) / dist x y * (L*M) := by
  have hsep : (s : ℝ) + (r : ℝ) < dist x y := by
    linarith only [hd, le_max_left (s : ℝ) (r : ℝ), le_max_right (s : ℝ) (r : ℝ),
      Nat.cast_nonneg (α := ℝ) s]
  have hsep' : (r : ℝ) + (s : ℝ) < dist y x := by rwa [add_comm, dist_comm]
  have hx := wall_box hs hX hsX
  have hy := wall_box hr hY hrY
  have hh := pair_covariance hν hd (hX.gibbsAverage _) hx (hY.gibbsAverage _) hy hL hM
  rw [wall_mean hν s hX, wall_mean hν r hY] at hh
  have he := integral_wall_mul hν y hY ((hX.gibbsAverage _).translate x) (spectator hsep' hx)
  simp only [mul_comm (Y _), mul_comm (gibbsAverage (box (r-1)) Y _)] at he
  rw [integral_wall_mul hν x hX (hY.translate y) (spectator hsep hrY), he]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
