module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real oscillation estimate transfers to the derivative at the cost of an arbitrarily small power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

theorem estimate (hp : 0 < p) (he : ε ∈ Ioo (0:ℝ) 1) (hK : 1 ≤ K) :
    ∃ A ≥ (1:ℝ), ∀ {F : Frame} {w : Window} {a C D : ℝ}
      {f g ω : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3},
      0 < F.ρ → IsBoundedObservable F.A → CompactSource f → CompactSource g →
      0 ≤ C → D ∈ Ioc (0:ℝ) 1 →
      Series K (partition F f g) → Controlled C p (weighted F w a f ω J i g) →
      (∀ t ∈ Icc (0:ℝ) (1/2), |change F w a f ω J i g t| ≤ C*D) →
      |derivative F w a f ω J i g| ≤ A*C*D^(1-ε) := by
  obtain ⟨A,hA,h⟩ := Interpolate.forward hp he
  have h₁ := zero_lt_one.trans_le hK
  refine ⟨4*A*K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hK,?_⟩
  intro F w a C D f g ω J i hρ hB hf hg hc hd hs hu hm
  have ht : Controlled (2*K*C) p (weighted F w a f ω J i g) := by
    intro r hr
    obtain ⟨k,hk,hv⟩ := hu _ hr
    have hl : C ≤ 2*K*C := le_mul_of_one_le_left hc (by linarith only [hK])
    exact ⟨_,hk.mono (mul_le_mul_of_nonneg_right hl (rpow_nonneg hr.1.le _)),
      fun t ht => (hv _ ht).trans (mul_le_mul_of_nonneg_right hl hr.1.le)⟩
  have hb := h (by positivity) hd ht (fun t h' => by
    rw [weighted,abs_mul]
    exact (mul_le_mul (hm t h') (series_bound hs h') (abs_nonneg _)
      (mul_nonneg hc hd.1.le)).trans_eq (by ring))
  have hh := hb.derivative (derivative_weighted hρ hB hf hg hs)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
