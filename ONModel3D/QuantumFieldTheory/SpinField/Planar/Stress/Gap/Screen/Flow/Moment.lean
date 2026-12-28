module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exponential

/-!
# Even moments after a finite Gibbs update

The free-volume estimates use the very same update as the limiting
state, including the choice of the spin outside the free volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

open Construction

theorem update_continuous {X : Observable} (hx : Continuous X) (Λ : Finset Site) :
    Continuous (gibbsAverage Λ X) :=
  continuous_update_reading betaChi Λ ⟨_, hx⟩

theorem Pin.exponential (hc : Pin Λ S d C) (hS : S ⊆ incidentBonds Λ)
    (h : neighborhood Λ ⊆ Ω) (σ : SpinConfiguration 2) (t : ℝ) :
    (∫ τ, Real.exp (t * gibbsAverage Λ (probe S d) τ)
      ∂(volumeLaw betaChi Ω 0 σ).toMeasure) ≤ Real.exp (t^2 * C / 2) := by
  have hp := update_continuous (continuous_probe S d) Λ
  have hr := update_continuous (continuous_ratio S d t) Λ
  let F : C(SpinConfiguration 2,ℝ) := ⟨ratio S d t, continuous_ratio S d t⟩
  have he : (∫ τ, gibbsAverage Λ (ratio S d t) τ ∂(volumeLaw betaChi Ω 0 σ).toMeasure) =
      ∫ τ, ratio S d t τ ∂(volumeLaw betaChi Ω 0 σ).toMeasure := by
    refine Eq.trans ?_ (integral_resample_of_interior betaChi h 0 σ F).symm
    exact integral_congr_ae (.of_forall fun τ => integral_updateLaw betaChi Λ τ F)
  refine (integral_mono ((continuous_const.mul hp).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((continuous_const.mul hr).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (hc.conditional hS t)).trans ?_
  simp only [Pi.mul_apply, integral_const_mul, he]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (free_ratio hS h d t σ)

theorem Pin.full {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hc : Pin Λ S d C) (hS : S ⊆ incidentBonds Λ)
    (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    (∫ τ, Real.exp (t * gibbsAverage Λ (probe S d) τ) ∂ν.toMeasure) ≤
      Real.exp (t^2 * C / 2) := by
  let F : C(SpinConfiguration 2, ℝ) :=
    ⟨_, (continuous_const.mul (update_continuous (continuous_probe S d) Λ) :
      Continuous fun τ => t * gibbsAverage Λ (probe S d) τ).rexp⟩
  have hs := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hi := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp hs
  refine le_of_tendsto hi ?_
  filter_upwards [eventually_subset_box (neighborhood Λ)] with k hk
  exact hc.exponential hS hk (exterior 0) t

theorem Pin.even {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hc : Pin Λ S d C) (hC : 0 ≤ C) (hS : S ⊆ incidentBonds Λ)
    (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    (∫ τ, |gibbsAverage Λ (probe S d) τ| ^ (2*k) ∂ν.toMeasure) ≤
      ((2*k).factorial : ℝ) * Real.exp (1/2) * C^k := by
  simpa only [pow_mul, sq_abs] using even_moment_of_exponential_bound
    (update_continuous (continuous_probe S d) Λ) hC (hc.full hS hν) k

theorem Pin.first (hc : Pin Λ S d C) (hC : 0 ≤ C) (hS : S ⊆ incidentBonds Λ)
    (h : neighborhood Λ ⊆ Ω) (σ : SpinConfiguration 2) :
    (∫ τ, |gibbsAverage Λ (probe S d) τ| ∂(volumeLaw betaChi Ω 0 σ).toMeasure) ≤
      Real.sqrt C := by
  have hf := update_continuous (continuous_probe S d) Λ
  have hu := second_moment_of_exponential_bound hf hC (hc.exponential hS h σ)
  have hh := integral_abs_sq_le (volumeLaw betaChi Ω 0 σ) hf
  exact (Real.le_sqrt_of_sq_le (hh.trans hu))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
