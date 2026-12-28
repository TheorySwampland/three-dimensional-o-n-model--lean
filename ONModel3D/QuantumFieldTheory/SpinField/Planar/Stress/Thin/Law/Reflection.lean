module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeStep

/-!
# Reflection positivity for the scalar pin field

The whole wall of any strictly positive sampled point stays on that
side of the microscopic mirror. Truncation needs only the scalar
polynomial of this common set of local variables.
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

open NonGaussian OrderedPhase.Wick
open Stiffness.Joint (mirror_positive mirror_preserving)

variable {I : Type} [Fintype I]

private theorem finite_positive (hν : IsFreeBoundaryState betaChi ν)
    {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    (w : Normal) (c : I → ℝ) (a : I → Word 1) (ha : ∀ i, (a i).Positive w) (n : ℕ) :
    0 ≤ ∫ σ, trim n (fieldPolynomial c (fun i => (a i).test) (grid ν s q σ)) *
      trim n (fieldPolynomial c (fun i => ((a i).flip w).test) (grid ν s q σ))
        ∂ν.toMeasure := by
  obtain ⟨A, hA, hside, hD⟩ := Covariance.grid_side hν s q hs hq w
  let P (σ) := trim n (fieldPolynomial c (fun i => (a i).test) (grid ν s q σ))
  have hc : Continuous P := (continuous_trim _).comp
    ((continuous_fieldPolynomial _ _).comp (continuous_grid _ _ _))
  have hd : DependsOn P A := by
    intro σ τ he
    refine congrArg (trim n) (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_)
    exact Finset.prod_congr rfl fun j _ => hD _ ((ha i).2 j) he
  have hp := mirror_positive (Threshold.reflected hν).1 w A hA hside P
    ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩
  refine hp.trans_eq (integral_congr_ae (Eventually.of_forall fun σ =>
    congrArg (P σ * ·) (congrArg (trim n) ?_)))
  refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  exact Finset.prod_congr rfl fun j _ => Covariance.grid_mirror hν s q hs hq w _ σ

theorem Row.reflects (r : Row ν s q μ C) (hν : IsFreeBoundaryState betaChi ν)
    (w : Normal) (c : I → ℝ) (a : I → Word 1) (ha : ∀ i, (a i).Positive w) :
    0 ≤ ∑ i, ∑ j, c i * c j * wordPair μ (a i) ((a j).flip w) := by
  let f := fun i => (a i).test
  let g := fun i => ((a i).flip w).test
  have hF := continuous_fieldPolynomial c f
  have hG := continuous_fieldPolynomial c g
  have hi := integrable_fieldPolynomial_mul r.integrable c f c g
  have h : 0 ≤ ∫ ω, fieldPolynomial c f ω * fieldPolynomial c g ω ∂μ.toMeasure :=
    ge_of_tendsto' (trim_tendsto hF hG hi) fun n =>
      ge_of_tendsto' (r.trim_weak hF hG n) fun j =>
        finite_positive hν (r.width j) (r.positive j) w c a ha n
  rw [integral_fieldPolynomial_mul r.integrable] at h
  simpa only [wordPair_eq, f, g] using h

private theorem word_mirror (hν : IsFreeBoundaryState betaChi ν) {s q : ℕ}
    (hs : 1 ≤ s) (hq : 1 ≤ q) (w : Normal) (a : Word 1) (σ : SpinConfiguration 2) :
    (a.flip w).read (grid ν s q σ) = a.read (grid ν s q (σ ∘ w.mirror.site)) :=
  Finset.prod_congr rfl fun _ _ => (Covariance.grid_mirror hν s q hs hq w _ σ).symm

private theorem flip_flip (w : Normal) (a : Word 1) : (a.flip w).flip w = a := by
  cases a with
  | mk n v =>
    refine congrArg (Word.mk n) (funext fun i => SchwartzMap.ext fun x => ?_)
    change v i (w.mirror.reflect (w.mirror.reflect x)) = v i x
    rw [w.mirror.reflect_involutive]

private theorem word_pair_integrable (r : Row ν s q μ C) (a b : Word 1) :
    Integrable (fun ω => a.read ω * b.read ω) μ.toMeasure := by
  simpa only [Word.read, Fin.prod_univ_add, Fin.append_left, Fin.append_right] using
    r.integrable _ (Fin.append a.test b.test)

theorem Row.symmetry (r : Row ν s q μ C) (hν : IsFreeBoundaryState betaChi ν)
    (w : Normal) (a b : Word 1) :
    wordPair μ (a.flip w) b = wordPair μ a (b.flip w) := by
  have ha (v : Word 1) : Continuous v.read := continuous_product v.test
  refine tendsto_nhds_unique_of_eventuallyEq
    (trim_tendsto (ha (a.flip w)) (ha b) (word_pair_integrable r _ _))
    (trim_tendsto (ha a) (ha (b.flip w)) (word_pair_integrable r _ _))
    (Eventually.of_forall fun n => ?_)
  refine tendsto_nhds_unique_of_eventuallyEq
    (r.trim_weak (ha (a.flip w)) (ha b) n)
    (r.trim_weak (ha a) (ha (b.flip w)) n) (Eventually.of_forall fun j => ?_)
  let F := fun σ => trim n (a.read (grid ν (s j) (q j) σ)) *
    trim n ((b.flip w).read (grid ν (s j) (q j) σ))
  have hF : Continuous F :=
    ((continuous_trim n).comp ((ha a).comp (continuous_grid _ _ _))).mul
      ((continuous_trim n).comp ((ha _).comp (continuous_grid _ _ _)))
  have hp := mirror_preserving (Threshold.reflected hν).1 w
  have he : (∫ σ, F (σ ∘ w.mirror.site) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) he
  change trim n ((a.flip w).read _) * trim n (b.read _) = F (σ ∘ w.mirror.site)
  unfold F
  rw [word_mirror hν (r.width j) (r.positive j) w a σ,
    ← word_mirror hν (r.width j) (r.positive j) w (b.flip w) σ, flip_flip]

theorem Row.moment (r : Row ν s q μ C) (hν : IsFreeBoundaryState betaChi ν) :
    MomentData μ :=
  ⟨r.integrable, r.continuous, fun x _ => r.stationary hν x, r.symmetry hν,
    fun w _ _ => r.reflects hν w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
