module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Reading
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The functional on families of lattice readings

The pairing with the far source, in units of the square of its mirror
norm, is bounded by the first absolute moment. A fixed ultrafilter on the
sequence of radii gives a limit for every bounded family, without any
compactness of the lattice correlations.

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

open Functional (Word)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Y Z : ℕ → Observable} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The mirror norm of the source at its own distance. -/
def amount (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ) : ℝ :=
  mirror ν (odds ν a b r) h

/-- The normalized pairing at one index. -/
def ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    (Z : ℕ → Observable) (j : ℕ) : ℝ :=
  (∫ σ, Z j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) / amount ν a b (r j) (h j) ^ 2

/-- The limit along one ultrafilter finer than the sequence. -/
def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    (Z : ℕ → Observable) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (ratio ν a b r h Z)

/-- The functional on words at the resolutions of the extremal sequence. -/
def functional (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a b : ℕ) (r h : ℕ → ℕ) (w : Word) : ℝ :=
  value ν a b r h fun j => reading z (r j) w

theorem hyper_le {P : ℕ → Prop} (hp : ∀ᶠ j in atTop, P j) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), P j := by
  rw [← Nat.cofinite_eq_atTop] at hp
  exact hyperfilter_le_cofinite hp

/-- Every bounded sequence has its limit along the ultrafilter. -/
theorem tends_limit {u : ℕ → ℝ} {C : ℝ} (hu : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), |u j| ≤ C) :
    Tendsto u (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ : Filter ℕ) u)) := by
  have hm : Set.Icc (-C) C ∈ (hyperfilter ℕ).map u := hu.mono fun j hj => abs_le.mp hj
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem Extremal.amount_pos (he : Extremal ν a b η r h A) (j : ℕ) :
    0 < amount ν a b (r j) (h j) := by
  refine lt_of_le_of_lt ?_ (he.exceeds j)
  have := he.amplitude j
  have hA : 0 ≤ A j := (Nat.cast_nonneg j).trans this
  have hη := he.positive
  unfold bound
  positivity

/-- The bound by the first absolute moment. The support only has to be
larger than the source and small against its distance. -/
theorem Extremal.pairing (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ t : ℕ, r j < t → 8 * t < h j →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box t : Set Site) →
        |∫ σ, X σ * far ν a b (r j) (h j) σ ∂ν.toMeasure| ≤
          C * ((t : ℝ) / r j) ^ 2 * prediction X t * amount ν a b (r j) (h j) ^ 2 := by
  obtain ⟨K, hK, N, hN, hf⟩ := first hν ht
  have hη := he.positive
  refine ⟨K / η, div_pos hK hη, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with j hj t hr hh X hX hs
  have hj₁ : (1 : ℝ) ≤ A j :=
    (by exact_mod_cast (le_max_right N 1).trans hj : (1 : ℝ) ≤ j).trans (he.amplitude j)
  have hrj := he.large j
  have hr₀ : (0 : ℝ) < r j := by exact_mod_cast (by omega : 0 < r j)
  have hh₀ : (0 : ℝ) < h j := by exact_mod_cast (by omega : 0 < h j)
  have hA : 0 < A j := zero_lt_one.trans_le hj₁
  have hc := he.amount_pos j
  have hP := project_local' hX hs
  have hp := project_prediction hX hs (by omega)
  have hq := prediction_nonneg X t
  have h₁ := hf (single 0) (A j) hj₁ t (h j) (by omega) hh
    (fun s hs hs' => he.earlier j s (h j) (by omega) (by omega) hs' (by omega)) _ hP
  have hpl := (hP.local ν).enlarge (by omega : t ≤ h j)
  have hol : InBox ν (h j) (odds ν a b (r j)) := by
    refine ((odds_test ν a b (r j)).local ν).enlarge ?_
    omega
  have hpair (s : ℝ) (hs : |s| = 1) : s * (∫ σ, project X σ * far ν a b (r j) (h j) σ
      ∂ν.toMeasure) ≤ mirror ν (project X) (h j) * amount ν a b (r j) (h j) := by
    have h := Shell.mirror_pair_le hν (hpl.smul s).measurable (hpl.smul s).memLp
      (hpl.smul s).dependsOn hol.measurable hol.memLp hol.dependsOn le_rfl
    rw [Shell.mirror_smul, hs, one_mul] at h
    refine le_trans (le_of_eq ?_) h
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [Pi.smul_apply, smul_eq_mul, far, mul_assoc])
  have h₂ : |∫ σ, X σ * far ν a b (r j) (h j) σ ∂ν.toMeasure| ≤
      mirror ν (project X) (h j) * amount ν a b (r j) (h j) := by
    rw [← pairing_project hν hX, abs_le']
    exact ⟨by simpa using hpair 1 (by simp), by simpa using hpair (-1) (by simp)⟩
  have hex : A j * ((r j : ℝ) / h j) ^ 2 * η < amount ν a b (r j) (h j) := by
    have h := he.exceeds j
    unfold bound at h
    rwa [Real.rpow_two] at h
  refine h₂.trans ?_
  rw [sq (amount ν a b (r j) (h j)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h₁.trans ?_) hc.le
  calc
    _ ≤ K * A j * ((t : ℝ) / h j) ^ 2 * prediction X t :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = K / η * ((t : ℝ) / r j) ^ 2 * prediction X t *
        (A j * ((r j : ℝ) / h j) ^ 2 * η) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hex.le (by positivity)

/-- The source is positive on folded words. -/
theorem ratio_nonneg (hν : IsFreeBoundaryState betaChi ν) {Z : ℕ → Observable} {j : ℕ}
    (hZ : Displacement.Fold.Positive (Z j)) : 0 ≤ ratio ν a b r h Z j := by
  have hs := (Displacement.Fold.both_positive ν (le_refl (3 * r j)) (2 * a + 1)
    (2 * b + 1)).turn (h j)
  exact div_nonneg ((hZ.mul hs).integral hν) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
