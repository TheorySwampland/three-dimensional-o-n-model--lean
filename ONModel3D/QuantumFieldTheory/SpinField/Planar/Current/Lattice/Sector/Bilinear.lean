module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.First

/-!
# The pairing of a local reading with the far source

Only the part in the class pairs with the far source. Reflection
positivity and the first-moment control bound the pairing by the free
absolute prediction, with the square of the ratio of radii and in units
of the square of the mirror norm of the source.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y Z : Observable} {n a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem turn_free (hν : IsFreeBoundaryState betaChi ν) (j : Fin 2) (X : Observable) :
    (∫ σ, X (turn j σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
  (show MeasurePreserving (turn j) ν.toMeasure ν.toMeasure from
    ⟨(turn j).measurable, congrArg ProbabilityMeasure.toMeasure
      (rotate_free (Displacement.Fold.reflect j) hν)⟩).integral_comp
        (turn j).measurableEmbedding X

theorem negate_free (hν : IsFreeBoundaryState betaChi ν) (X : Observable) :
    (∫ σ, X (negate σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
  (turn_free hν 0 (fun σ => X (turn 1 σ))).trans (turn_free hν 1 X)

theorem mirror_free (hν : IsFreeBoundaryState betaChi ν) (hX : Measurable X) :
    (∫ σ, X (σ ∘ M) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  rw [show M = axisReflection 0 0 from Parity.axial_point 0]
  exact Shell.integral_flip hν 0 0 hX

theorem mirror_back (σ : SpinConfiguration 2) : (σ ∘ M) ∘ M = σ :=
  funext fun x => congrArg σ (Displacement.Fold.M_M x)

theorem bounded_turn (hX : IsBoundedObservable X) (j : Fin 2) :
    IsBoundedObservable (fun σ => X (turn j σ)) := Report.Projection.rotate_bounded j hX

theorem bounded_negate (hX : IsBoundedObservable X) :
    IsBoundedObservable (fun σ => X (negate σ)) := bounded_turn (bounded_turn hX 1) 0

theorem project_apply (X : Observable) (σ : SpinConfiguration 2) :
    project X σ = 1 / 4 * (X σ + X (negate σ) - X (σ ∘ M) - X (negate (σ ∘ M))) := by
  change 1 / 2 * (1 / 2 * (X σ + X (negate σ)) - 1 / 2 * (X (σ ∘ M) + X (negate (σ ∘ M)))) = _
  ring

/-- Only the projection contributes. -/
theorem pairing_project (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (r h : ℕ) : (∫ σ, project X σ * far ν a b r h σ ∂ν.toMeasure) =
      ∫ σ, X σ * far ν a b r h σ ∂ν.toMeasure := by
  let F := far ν a b r h
  have hF : IsBoundedObservable F := far_bounded ν a b r h
  have hx₁ := bounded_negate hX
  have h₀ := (hX.mul hF).integrable ν
  have h₁ := (hx₁.mul hF).integrable ν
  have h₂ := ((hX.reindex M).mul hF).integrable ν
  have h₃ := ((hx₁.reindex M).mul hF).integrable ν
  have e₁ : (∫ σ, X (negate σ) * F σ ∂ν.toMeasure) = ∫ σ, X σ * F σ ∂ν.toMeasure := by
    rw [← negate_free hν fun σ => X σ * F σ]
    exact integral_congr_ae (.of_forall fun σ => by simp only [F, far_negate])
  have em {Y : Observable} (hY : IsBoundedObservable Y) :
      (∫ σ, Y (σ ∘ M) * F σ ∂ν.toMeasure) = -∫ σ, Y σ * F σ ∂ν.toMeasure := by
    rw [← mirror_free hν (hY.mul hF).1, ← integral_neg]
    exact integral_congr_ae (.of_forall fun σ => by simp only [F, far_mirror, mul_neg, neg_neg])
  have hs (σ) : project X σ * F σ = 1 / 4 * (X σ * F σ + X (negate σ) * F σ -
      X (σ ∘ M) * F σ - X (negate (σ ∘ M)) * F σ) := by
    rw [project_apply]
    ring
  change (∫ σ, project X σ * F σ ∂ν.toMeasure) = _
  simp_rw [hs]
  rw [integral_const_mul]
  erw [integral_sub ((h₀.add h₁).sub h₂) h₃, integral_sub (h₀.add h₁) h₂, integral_add h₀ h₁]
  rw [e₁, em hX, show (∫ σ, X (negate (σ ∘ M)) * F σ ∂ν.toMeasure) = _ from em hx₁, e₁]
  ring

theorem prediction_turn (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 0 < n) (j : Fin 2) : prediction (fun σ => X (turn j σ)) n = prediction X n := by
  have he (σ : SpinConfiguration 2) : gibbsAverage (box (n - 1)) (fun σ => X (turn j σ)) σ =
      gibbsAverage (box (n - 1)) X (turn j σ) := by
    rw [gibbsAverage_finite (bounded_turn hX j).1, gibbsAverage_finite hX.1]
    change _ = finiteExpectation betaChi (box (n - 1))
      (Displacement.Fold.reflect j ∘ fun x => (σ x).val)
        (fun η => X (fillRegion _ (rotateConfig (Displacement.Fold.reflect j) σ) η))
    rw [rotate_expectation]
    refine congrArg (finiteExpectation _ _ _) (funext fun η => ?_)
    rw [rotate_fill]
  rw [prediction_wall (bounded_turn hX j).1, prediction_wall hX.1]
  simp_rw [he]
  have hw := hX.gibbsAverage (box (n - 1))
  exact integral_freeCube_rotate hw.1.abs
    (fun σ τ h => congrArg abs (Report.support hX.1 hn hs h)) (Displacement.Fold.reflect j)

theorem turn_depends (hs : DependsOn X (box n : Set Site)) (j : Fin 2) :
    DependsOn (fun σ => X (turn j σ)) (box n : Set Site) :=
  fun _ _ h => hs fun x hx => congrArg (rotatePoint _) (h x hx)

theorem project_prediction (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hn : 0 < n) : prediction (project X) n ≤ prediction X n := by
  have h₁ : prediction (fun σ => X (negate σ)) n = prediction X n :=
    (prediction_turn (bounded_turn hX 1) (turn_depends hs 1) hn 0).trans
      (prediction_turn hX hs hn 1)
  have hb := bounded_negate hX
  have hm (Y : Observable) : prediction (fun σ => Y (σ ∘ M)) n = prediction Y n := by
    rw [show M = _ from (Parity.axial 0).reindex]
    exact prediction_signedPermutation Y n _ _
  have hk := prediction_add_le hX hb n
  have hd := prediction_add_le (hX.add hb) (((hX.add hb).reindex M).smul (-1)) n
  rw [prediction_smul, hm] at hd
  have he : project X = (1 / 4 : ℝ) • ((X + fun σ => X (negate σ)) +
      (-1 : ℝ) • fun σ => (X + fun σ => X (negate σ)) (σ ∘ M)) := by
    funext σ
    rw [project_apply]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [he, prediction_smul]
  rw [h₁] at hk
  norm_num at hd ⊢
  linarith only [hk, hd]

theorem project_local' (hX : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site)) :
    Test n (project X) (single 0) := by
  have hc : IsBoundedObservable (keep X) := (hX.add (bounded_negate hX)).smul _
  have hk : DependsOn (keep X) (box n : Set Site) := by
    intro σ τ h
    simp only [keep, Pi.smul_apply, Pi.add_apply, Function.comp_apply, hs h,
      show X (negate σ) = X (negate τ) from turn_depends (turn_depends hs 1) 0 h]
  have hl := Displacement.Fold.local_skew (⟨hc, hk⟩ : Local n (keep X))
  refine test_single (hl.bounded.smul _) (fun σ τ h => ?_) (fun σ => ?_) (fun σ => ?_)
  · simp only [project, Pi.smul_apply, hl.depends h]
  · simp only [project_apply, negate_twice, negate_comp]
    ring
  · change project X (σ ∘ M) = _
    simp only [project_apply, mirror_back]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
