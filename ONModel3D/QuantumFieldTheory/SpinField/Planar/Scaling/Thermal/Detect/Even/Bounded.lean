module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Signed bounded observables gain the full power of the cross response,
with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open WallGate
open Mesh.Grid (centered)
open StatisticalMechanics (free_isGibbs integral_update_of_gibbs updateLaw)

variable {β : ℝ}

namespace Even

open Stress.Fixed.Construction.Displacement.Even

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r h s d : ℕ}
    {X : Observable} {σ C K M p : ℝ}

private theorem ratio_choice (hσ : 0 < σ) (C K : ℝ) :
    ∃ d : ℕ, 4 ≤ d ∧ 2*K ≤ d ∧ max C 1 * (2/(d:ℝ))^σ ≤ 1/4 := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_atTop hσ).comp hh
  obtain ⟨d, hd, hd', h₂⟩ := ((eventually_ge_atTop 4).and
    ((hh.eventually_ge_atTop (2*K)).and
      (h₁.eventually_ge_atTop (4*max C 1*(2:ℝ)^σ)))).exists
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨d, hd, hd', ?_⟩
  change 4*max C 1*(2:ℝ)^σ ≤ (d : ℝ)^σ at h₂
  rw [Real.div_rpow (by norm_num) hd0.le, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h₂]

private theorem rate_bound (hσ : 0 < σ) (hp : p ≤ 2*σ)
    (hr : 1 ≤ r) (hs : r ≤ s) (hh : s ≤ 2*h)
    (hM : 0 ≤ M) (C : ℝ) :
    20 * (max C 1 * (((r+1:ℕ):ℝ)/h)^σ)^2 * M ≤
      (20 * (max C 1)^2 * (4:ℝ)^(2*σ)) * ((r:ℝ)/s)^p * M := by
  have h₁ : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h₂ : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have he : ((r+1:ℕ):ℝ)/h ≤ 4 * ((r:ℝ)/s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
    exact_mod_cast (calc
      (r+1)*s ≤ (2*r)*(2*h) := Nat.mul_le_mul (by omega) hh
      _ = 4*r*h := by ring)
  apply mul_le_mul_of_nonneg_right _ hM
  rw [mul_pow, ← Real.rpow_two ((((r+1:ℕ):ℝ)/h)^σ), ← Real.rpow_mul (by positivity),
      mul_comm σ (2:ℝ),
    ← mul_assoc, mul_assoc _ ((4:ℝ)^(2*σ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz := Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ 2*σ)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one h₁]; exact_mod_cast hs) hp)
    (by positivity))

private theorem comparison_scale (hσ : 0 < σ) (hC : 0 < C) (hK : 0 < K)
    (hp : p ≤ 2*σ) :
    ∃ U : ℝ, 0 < U ∧ ∃ k : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ s : ℕ, k*r ≤ s →
      ∃ h : ℕ, r+1 < h ∧ h < s ∧ K*(r+1:ℕ) ≤ h ∧
        max C 1 * (((r+1:ℕ):ℝ)/h)^σ ≤ 1/4 ∧
        ∀ M : ℝ, 0 ≤ M → 20 * (max C 1 * (((r+1:ℕ):ℝ)/h)^σ)^2 * M ≤
          U * ((r:ℝ)/s)^p * M := by
  obtain ⟨d, hd, hk, hh⟩ := ratio_choice hσ C K
  refine ⟨20 * (max C 1)^2 * (4:ℝ)^(2*σ), by positivity, 2*d, ?_⟩
  intro r hr s hs
  have hd' : 4*r ≤ d*r := Nat.mul_le_mul_right _ hd
  rw [mul_assoc] at hs
  have hl : d*r ≤ s-1 := by omega
  have hk' : K*((r+1:ℕ):ℝ) ≤ ((s-1:ℕ):ℝ) := calc
    _ ≤ K*(2*r) := mul_le_mul_of_nonneg_left (by exact_mod_cast (show r+1 ≤ 2*r by omega)) hK.le
    _ = 2*K*r := by ring
    _ ≤ (d:ℝ)*r := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r)
    _ ≤ _ := by exact_mod_cast hl
  have hy : max C 1 * (((r+1:ℕ):ℝ)/((s-1:ℕ):ℝ))^σ ≤ 1/4 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ hσ.le) (by positivity)) hh
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < s-1)) (by positivity)]
    exact_mod_cast (calc
      (r+1)*d ≤ (2*r)*d := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(d*r) := by ring
      _ ≤ 2*(s-1) := Nat.mul_le_mul_left _ hl)
  exact ⟨s-1, by omega, by omega, hk', hy, fun _ hM =>
    rate_bound hσ hp hr (by omega) (by omega) hM C⟩

/-- An even test need only be fixed by the two internal sign reflections. -/
theorem signedBounded_of_power
    (ho : Thin.PowerOne σ C K) (ht : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C) (hK : 0 < K) (hp : p ≤ 2*σ) :
    ∃ U : ℝ, 0 < U ∧ ∃ k : ℕ, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ r : ℕ, 1 ≤ r → ∀ X : Observable, Continuous X →
      DependsOn X (box r : Set Site) → Signed X → ∀ M : ℝ, (∀ ω, |X ω| ≤ M) →
      ∀ s : ℕ, k*r ≤ s → mirror ν (centered ν X) s ≤ U * ((r:ℝ)/s)^p * M := by
  obtain ⟨U,hU,k,hk⟩ := comparison_scale hσ hC hK hp
  refine ⟨U,hU,k,?_⟩
  intro β ν hν r hr X hX hf hi M hm s hs
  obtain ⟨h,hh,hh',hK',hy,hu⟩ := hk r hr s hs
  exact (mirror_continuous hν ho ht hσ hC (Nat.succ_pos _) hh hh' hK' hy hX
    (dependsOn_box_mono (Nat.le_succ r) hf) hi hm).trans
    (hu M ((abs_nonneg _).trans (hm (exterior 0))))

end Even

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
