module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Equality
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AlignedMoment

/-! The aligned first moment dominates each phase of the original
one-site reading. Compare powers inside a finite update before retaining
the resulting linear harmonic bound at the stationary limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (coord continuous_coord discRadius discRadius_nonneg)
open Amplitude (alignedExterior alignedUpdate circleLaw inside regenerate updateSample
  integral_circleLaw integral_regenerate integral_alignedUpdate continuous_regenerate_pr
  continuous_aligned_regenerate continuous_coordinate)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site} {x : Site}

theorem regenerate_phase_eq (hij : i ≠ j) (β : ℝ) (hx : x ∈ D) (a : Circle)
    (U : Record i j) (τ : SpinConfiguration N) :
    regenerate hij β D U τ (fun σ => ((a : ℂ) * coord i j (σ x)).re) =
      discRadius (U x) * ∫ z, XY.realTest (XY.evaluation (⟨x,hx⟩ : ↥D)) a z
        ∂(circleLaw hij β τ (inside D U)).toMeasure := by
  rw [regenerate, ← integral_circleLaw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he : updateSample hij τ (inside D U) z x = Charge.joinSpin hij (U x, z ⟨x,hx⟩) :=
    dite_eq_left hx
  change ((a : ℂ) * coord i j (updateSample hij τ (inside D U) z x)).re =
    discRadius (U x) * XY.re (z ⟨x,hx⟩ * a)
  rw [he, Charge.coord_joinSpin, mul_comm (a : ℂ), mul_assoc, Complex.re_ofReal_mul,
    XY.re, Circle.coe_mul]

theorem integral_phase_le_alignedUpdate (hij : i ≠ j) (hβ : 0 ≤ β)
    (hg : IsGibbsState β μ) (hx : x ∈ D) (a : Circle) :
    (∫ σ, ((a : ℂ) * coord i j (σ x)).re ∂μ.toMeasure) ≤
      ∫ σ, (σ x).val i ∂(alignedUpdate hij β D μ).toMeasure := by
  have hc (b : Circle) : Continuous fun σ : SpinConfiguration N =>
      ((b : ℂ) * coord i j (σ x)).re :=
    Complex.continuous_re.comp (continuous_const.mul ((continuous_coord i j).comp
      (continuous_apply x)))
  have hi (s : Spin N) : (((1 : Circle) : ℂ) * coord i j s).re = s.val i := by simp [coord]
  simp_rw [← hi]
  rw [integral_alignedUpdate hij β D μ (hc 1), ← integral_regenerate hij hg D (hc a)]
  refine integral_mono
    ((continuous_regenerate_pr hij β D (hc a)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_aligned_regenerate hij β D (hc 1)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro τ
  dsimp only
  rw [regenerate_phase_eq hij β hx a, regenerate_phase_eq hij β hx 1]
  apply mul_le_mul_of_nonneg_left _ (discRadius_nonneg _)
  have he : Amplitude.extend τ (inside D (pr i j τ)) = pr i j τ := by
    funext y
    by_cases hy : y ∈ D <;> simp [Amplitude.extend, inside, hy]
  simpa only [he] using Length.circleLaw_le_aligned hij hβ τ (inside D (pr i j τ))
    (XY.evaluation ⟨x,hx⟩) a

theorem first_le_alignedUpdate (hij : i ≠ j) (hβ : 0 ≤ β)
    (hg : IsGibbsState β μ) (hx : (0 : Site) ∈ D) :
    magnetization μ i ≤ magnetization (alignedUpdate hij β D μ) i := by
  rw [magnetization_apply, magnetization_apply]
  simpa [coord] using integral_phase_le_alignedUpdate hij hβ hg hx 1

variable {hij : i ≠ j}

theorem Aligned.phase_le (h : Aligned hij β μ ν) (hβ : 0 ≤ β) (x : Site) (a : Circle) :
    (∫ σ, ((a : ℂ) * coord i j (σ x)).re ∂μ.toMeasure) ≤
      ∫ σ, (σ x).val i ∂ν.toMeasure := by
  refine h.retains.lower _ ((continuous_apply x).comp (continuous_coordinate i)) _ ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with D hD
  exact integral_phase_le_alignedUpdate hij hβ h.source (Finset.singleton_subset_iff.mp hD) a

theorem Aligned.first_le (h : Aligned hij β μ ν) (hβ : 0 ≤ β) :
    magnetization μ i ≤ magnetization ν i := by
  rw [magnetization_apply, magnetization_apply]
  simpa [coord] using h.phase_le hβ 0 1

theorem Aligned.harmonic_lower (h : Aligned hij β μ ν) (hβ : 0 ≤ β)
    (hm : 0 ≤ magnetization μ i) {l : ℕ} (hl : 0 < l) :
    (magnetization μ i)^(l^2) ≤ ∫ σ, Length.harmonic i j l (σ 0).val ∂ν.toMeasure := by
  refine h.retains.lower _ ((Length.continuous_harmonic i j l).comp (continuous_spin N 0)) _ ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with D hD
  have hx := Finset.singleton_subset_iff.mp hD
  exact (pow_le_pow_left₀ hm (first_le_alignedUpdate hij hβ h.source hx) _).trans
    (Length.alignedUpdate_charge hij hβ μ D hx hl).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
