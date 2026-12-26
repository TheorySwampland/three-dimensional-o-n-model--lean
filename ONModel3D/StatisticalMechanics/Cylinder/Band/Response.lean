module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Multiplier
import Mathlib.Tactic

/-! A finite cosine polynomial acts diagonally in the finite time
Fourier expansion. The total spectral mass on the axis is at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Finset
open Periodic (T law)
open Increment (wave)
open FixedCenter.Large.Spectrum (angle)

variable {N L : ℕ+} {n : ℕ} [NeZero n]

theorem site_le (β : ℝ) (i : Fin N) (x : T n L) : site β i x ≤ 1 := by
  have hi : Integrable (fun σ => (σ 0).val i * (σ x).val i) (law N L β n) :=
    ((continuous_site i 0).mul (continuous_site i x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (v : Spin N) : |v.val i| ≤ 1 :=
    (PiLp.norm_apply_le v.val i).trans_eq (norm_eq_of_mem_sphere v)
  have hm : ∀ σ : T n L → Spin N, (σ 0).val i * (σ x).val i ≤ 1 := by
    intro σ
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb (σ x))).trans (hb (σ 0))
  simpa only [site,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (1:ℝ)) hm

def response (L : ℕ+) (n : ℕ) [NeZero n] (β : ℝ) (i : Fin N)
    (x y : ZMod L.val) (a : ℕ →₀ ℝ) : ℝ :=
  a.sum fun j r => r * site (L := L) β i ((j : ZMod n),x,y)

theorem response_eq (L : ℕ+) (n : ℕ) [NeZero n] (β : ℝ) (i : Fin N)
    (x y : ZMod L.val) (a : ℕ →₀ ℝ) :
    response L n β i x y a =
      ∑ h : ZMod n, mode L β i x y h * wave a (angle h) := by
  unfold response wave Finsupp.sum
  simp_rw [invert_site β i,mul_sum,cos_time]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {δ u v : ℝ} {a : ℕ →₀ ℝ}

omit [NeZero n] in
theorem wave_bound (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v)
    (k : ℕ) (θ : ℝ) :
    |wave a θ| ≤ v + (u / (4*δ)^k) * (4*Real.sin θ ^ 2)^k := by
  rcases le_total (Real.sin θ ^ 2) δ with h | h
  · exact (hB θ h).trans (le_add_of_nonneg_right (by positivity))
  refine (hA θ).trans (le_add_of_nonneg_of_le hv ?_)
  have hp : 0 < (4 * δ)^k := by positivity
  calc
    _ = u / (4*δ)^k * (4*δ)^k := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
