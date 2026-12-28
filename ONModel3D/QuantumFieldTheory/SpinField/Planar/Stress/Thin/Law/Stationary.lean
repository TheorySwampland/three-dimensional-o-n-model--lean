module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Variation

/-!
# Spatial stationarity of the limiting moments

On compact windows each exact lattice translation of bounded physical
size eventually preserves the cutoff. The moving-observation estimate
and density of the compact windows remove both restrictions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

open NonGaussian
open Covariance (meshScale meshScale_val meshScale_grows norm_point)

private theorem eventual_cut {a : ℕ → Point 2} {x : Point 2}
    (ha : Tendsto a atTop (𝓝 x)) (hq : Tendsto q atTop atTop)
    (hf : HasCompactSupport ⇑f) :
    ∀ᶠ j in atTop, ∀ i ∉ box ((q j)^2), f (point (q j) i + a j) = 0 := by
  obtain ⟨R, hR⟩ := hf.isBounded.exists_norm_le
  have hbound := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq).eventually
    (eventually_ge_atTop (R + (‖x‖ + 1)))
  filter_upwards [hbound, hq.eventually (eventually_ge_atTop 1),
    ha.norm.eventually_le_const (lt_add_one _)] with j hj hj' hj'' i hi
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have h : ‖point (q j) i‖ ≤ q j := by
    calc
      _ = ‖point (q j) i + a j - a j‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hR _ hm) hj'').trans hj)
  rw [norm_point hj', div_le_iff₀ (Nat.cast_pos.mpr hj' : 0 < (q j : ℝ))] at h
  exact hi (mem_box_norm.mpr (by simpa only [sq, Nat.cast_mul] using h))

private theorem grid_tsum {n m : ℕ} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) (hf : ∀ i ∉ box (m^2), f (point m i) = 0) :
    grid ν n m σ f =
      ∑' i : Site, scale m * f (point m i) 0 * (H ν n i σ - 1) := by
  rw [grid_apply, reading, Laplace.read, tsum_eq_sum (s := box (m^2))]
  · rfl
  intro i hi
  simp [hf i hi]

private theorem grid_shift (hν : IsFreeBoundaryState betaChi ν) (s : ℕ → ℕ)
    {a : ℕ → Site} {x : Point 2}
    (ha : Tendsto (fun j => point (q j) (a j)) atTop (𝓝 x))
    (hq : Tendsto q atTop atTop) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ j in atTop, ∀ σ,
      grid ν (s j) (q j) σ (spatialShift (point (q j) (a j)) f) =
      grid ν (s j) (q j) (shift (center (s j) (-(a j))) σ) f := by
  filter_upwards [eventual_cut ha hq hf,
    eventual_cut (tendsto_const_nhds (x := (0 : Point 2))) hq hf] with j hj hi σ
  rw [grid_tsum ν σ (fun i hh => by rw [spatialShift_apply, hj i hh]),
    grid_tsum ν _ (fun i hh => by simpa using hi i hh),
    ← (Equiv.addLeft (a j)).tsum_eq (fun i =>
      scale (q j) * f (point (q j) i) 0 *
      (H ν (s j) i (shift (center (s j) (-(a j))) σ) - 1))]
  refine tsum_congr fun i => ?_
  have he : point (q j) (a j+i) = point (q j) i + point (q j) (a j) := by
    funext k
    simp only [point, Pi.add_apply, Int.cast_add, add_div, add_comm]
  simp only [Equiv.coe_addLeft, spatialShift_apply, he, H_translate hν, neg_add_cancel_left]

variable {m : ℕ}

theorem observations_moment (μ : FieldLaw 1) (v : Fin m → SpinTest 1) :
    (∫ x, ∏ i, x i ∂(observations μ v).toMeasure) = mixedMoment μ v := by
  have hc : Continuous (fun (ω : SpinField.Field 1) i => ω (v i)) :=
    continuous_pi fun _ => continuous_eval_const _
  have hp : Continuous (fun x : Fin m → ℝ => ∏ i, x i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  rw [observations, ProbabilityMeasure.toMeasure_map,
    integral_map hc.measurable.aemeasurable hp.aestronglyMeasurable]
  rfl

private theorem observations_shift (r : Row ν s q μ C)
    (hν : IsFreeBoundaryState betaChi ν) (x : Point 2) {v : Fin m → SpinTest 1}
    (hv : ∀ i, HasCompactSupport ⇑(v i)) :
    observations μ (fun i => spatialShift x (v i)) = observations μ v := by
  obtain ⟨a, ha⟩ := exists_tendsto_samplePoint (meshScale_grows r.grows) x
  have hat : Tendsto (fun j => point (q j) (a j)) atTop (𝓝 x) := by
    refine ha.congr fun j => ?_
    funext k
    change (a j k : ℝ) / (meshScale (q j)).val = (a j k : ℝ) / (q j)
    rw [meshScale_val (r.positive j)]
  let w (j : ℕ) (i : Fin m) := spatialShift (point (q j) (a j)) (v i)
  have hel := r.moving (w := w) (v := fun i => spatialShift x (v i))
    (fun i => ((continuous_spatialShift _).tendsto x).comp hat)
  refine tendsto_nhds_unique_of_eventuallyEq hel (r.fixed v) ?_
  filter_upwards [eventually_all.mpr fun i => grid_shift hν s hat r.grows (hv i)] with j hj
  let b := center (s j) (-a j)
  have he : vector ν (s j) (q j) (w j) = vector ν (s j) (q j) v ∘ shift b :=
    funext fun σ => funext fun i => hj i σ
  apply Subtype.ext
  change Measure.map (vector ν (s j) (q j) (w j)) ν.toMeasure =
    Measure.map (vector ν (s j) (q j) v) ν.toMeasure
  have hshift : MeasurePreserving (shift b) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary b
  rw [he, ← Measure.map_map (r.measurable_vector j v) (continuous_shift _).measurable,
    hshift.map_eq]

theorem Row.stationary (r : Row ν s q μ C)
    (hν : IsFreeBoundaryState betaChi ν) (x : Point 2) (v : Fin m → SpinTest 1) :
    mixedMoment μ (fun i => spatialShift x (v i)) = mixedMoment μ v := by
  have hd := dense_pi (α := fun _ : Fin m => SpinTest 1)
    (s := fun _ => {f : SpinTest 1 | HasCompactSupport ⇑f})
    Set.univ (fun _ _ => SchwartzMap.dense_hasCompactSupport)
  have hc : Continuous (fun u : Fin m → SpinTest 1 => fun i => spatialShift x (u i)) :=
    continuous_pi fun i =>
      (SchwartzMap.compSubConstCLM ℝ (-x)).continuous.comp (continuous_apply i)
  refine hd.induction (P := fun u => mixedMoment μ (fun i => spatialShift x (u i)) =
    mixedMoment μ u) ?_ (isClosed_eq ((r.continuous m).comp hc) (r.continuous m)) v
  intro u hu
  rw [← observations_moment, observations_shift r hν x (fun i => hu i (Set.mem_univ _)),
    observations_moment]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
