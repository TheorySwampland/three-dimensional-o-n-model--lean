module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A controlled collision error in the target changes only the common
uniform ceiling. All observations, test maps and the physical exponent
are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Reference Reference.Tuning Filter Finset
open scoped Classical
open Real (exp log)

variable {x y K ρ δ C C' V U : ℝ} {N : ℕ}

open Critical
variable {I : Type} [Fintype I] {s : Atlas.Resolution} {O : Atlas.Instrument s I}
    {Q : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)} {a : Schedule} {d τ : ℝ}
    {M P : SpinTest 2 → ℝ}

def enlarge (a : Schedule) (K : ℝ) : Schedule :=
  {a with D := max a.D (a.ceiling + 2*K)}

theorem ceiling (a : Schedule) (K : ℝ) :
    a.ceiling + 2*K ≤ (enlarge a K).ceiling :=
  ((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)

theorem compare (hK : 0 ≤ K) (hx : (1:ℝ)/2 ≤ x) (hy : (1:ℝ)/2 ≤ y)
    (he : |x-y| ≤ K * a.ρ^N) (h : a.Compared d N V U y) :
    (enlarge a K).Compared d N V U x := by
  have hb := (zero_lt_one.trans a.scale).le
  have hρ := a.bounds.decay
  refine ⟨le_trans ?_ (ceiling a K),restore hx hy he hK
    (mul_nonneg (pow_nonneg hb _) (sq_nonneg (a.u d))) hρ (ceiling a K) h.2⟩
  have he' := he.trans (mul_le_of_le_one_right hK (pow_le_one₀ hρ a.bounds.bounded))
  linarith only [he',h.1,le_abs_self (x-y),hK]

theorem fits (hK : 0 ≤ K)
    (h : ∀ f, p f ≤ 1 → (1:ℝ)/2 ≤ M f ∧ (1:ℝ)/2 ≤ P f ∧ |M f-P f| ≤ K*a.ρ^N)
    {X : Sample O N} (hx : X.Fits a Q p d τ P) :
    X.Fits (enlarge a K) Q p d τ M := by
  refine ⟨hx.count,⟨?_,?_⟩,?_⟩
  · intro f hf i
    have hu : 0 ≤ a.u d := Real.rpow_nonneg (zero_lt_one.trans a.scale).le _
    exact (hx.window.linear f hf i).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hu _))
  · intro f hf i j
    exact (hx.window.point f hf i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := h f hf
  exact compare hK h₁ h₂ h₃ (hx.comparison f hf)

theorem eventual (hK : 0 ≤ K) (hM : ∀ f, p f ≤ 1 → (3:ℝ)/4 ≤ M f)
    (P : ℕ → SpinTest 2 → ℝ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ f, p f ≤ 1 → |M f - P n f| ≤ K * a.ρ^n)
    (h : ∀ᶠ n : ℕ in atTop, ∃ x : Sample O n, x.Fits a Q p d τ (P n)) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Sample O n, x.Fits (enlarge a K) Q p d τ M := by
  have hr : a.ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg a.scale (neg_neg_of_pos a.decay)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one a.bounds.decay hr).const_mul K
  rw [mul_zero] at ht
  filter_upwards [he,h,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with n h₁ h₂ hn
  obtain ⟨x,hx⟩ := h₂
  refine ⟨x,fits hK ?_ hx⟩
  intro f hf
  have h₃ := h₁ f hf
  exact ⟨le_trans (by norm_num) (hM f hf),by
    linarith only [hM f hf,le_abs_self (M f-P n f),h₃.trans hn],h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
