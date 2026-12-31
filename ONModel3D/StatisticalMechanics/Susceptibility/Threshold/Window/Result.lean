module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Sample
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar.Result

/-! Uniform moments of the centered, cubically averaged reference
window. The centering always uses the full law, even when the moment
itself is evaluated in a finite free graph. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open PhaseDiagram Filter MeasureTheory Synchronous
open QuantumFieldTheory.SpinField Critical Planar.Scaling Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_boundary)
open Bond.Single.Outer (seed seed_windows)
open Infrared (Cubic)
open Smooth (cost cost_mono cost_one)
open Heated.Rigid.Truncate (high)
open Orbit (window window_eq)

variable {S : LatticeFamily} {f : RealTest} {p : ℕ} {ν : Law}

private theorem center_cost (ν μ : Law) (hp : 0 < p) (X : Reading) :
    cost μ.toMeasure hp (Infrared.center ν X) ≤
      cost μ.toMeasure hp X + cost ν.toMeasure hp X := by
  have he : Infrared.center ν X = Line.center ν X := by
    ext σ
    simp only [Infrared.center, Line.center, E_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.const_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
  rw [he]
  refine (Haar.moment_center ν μ hp X).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (cost_mono (hp := Nat.one_pos) hp X)
  rw [cost_one, E_apply]
  exact abs_integral_le_integral_abs

theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s, ∀ (Λ : Finset Site) (μ : Law),
      (μ = XY.freeLaw betaChi Λ ∨ μ = ν) → box (2*s) ⊆ Λ →
      cost μ.toMeasure hp (window ν hS f hs) ≤ C := by
  obtain ⟨K, hK, hz⟩ := probe hν hS hf
  let B (γ : Cubic) := cap 1 p (envelope (seed.rotate γ)) K
  have hB (γ : Cubic) : 0 < B γ := cap_pos _ _ (envelope_nonneg _) hK.le
  have hpos : 0 < ∑ γ, (B γ + B γ) :=
    Finset.sum_pos (fun γ _ => add_pos (hB γ) (hB γ)) Finset.univ_nonempty
  refine ⟨(48:ℝ)⁻¹ * ∑ γ, (B γ + B γ), mul_pos (by norm_num) hpos, ?_⟩
  filter_upwards [hz] with s h hs Λ μ hμ hΛ
  have he : ν = XY.freeState betaChi := free_unique hν free_boundary
  have hc (γ : Cubic) (τ : Law) (ht : τ = XY.freeLaw betaChi Λ ∨ τ = ν) :
      cost τ.toMeasure hp
        (Infrared.sample hS (probeUnit ν S f) (reciprocal s hs) (seed.rotate γ)) ≤ B γ := by
    have hv := sample_moment hS (seed_windows.inner.admissible.rotate γ)
      (fits_one (seed_windows.near.rotate γ)) hp hs hK.le (h hs)
      (ht.imp_right fun hτ => hτ.trans he) hΛ [] (by decide)
    simpa only [List.length_nil, pow_zero, one_mul, diff_nil] using hv
  rw [window_eq, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 48⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.map_sum_le_sum (cost μ.toMeasure hp) _ _).trans
    (Finset.sum_le_sum fun γ _ => (center_cost ν μ hp _).trans
      (add_le_add (hc γ μ hμ) (hc γ ν (.inr rfl))))) (by norm_num)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s,
      cost ν.toMeasure hp (window ν hS f hs) ≤ C := by
  obtain ⟨C, hC, h⟩ := bounds hν hS hf p hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with s h hs
  exact h hs _ ν (.inr rfl) (Finset.Subset.refl _)

theorem start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s,
      high betaChi p (window ν hS f hs) s ≤ C := by
  obtain ⟨C, hC, h⟩ := bounds hν hS hf p hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with s h hs
  refine (Haar.high_le betaChi hp hs _).trans ?_
  rw [Moment.freeCube_eq]
  exact h hs _ _ (.inl rfl) (Cut.box_subset (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
