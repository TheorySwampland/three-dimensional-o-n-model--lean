module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform error at each site gives the fourth power of the physical radius in the moment. -/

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

namespace Trim

variable {R E h D' : ℝ} {u₁ u₂ : ℝ → ℝ}

variable {d : ℝ}

theorem volume_budget (hr : 1 ≤ R * exp F.t) (w : Window) (i : Fin 3) (d : ℝ) (hc : 0 ≤ C) :
    ((belt F w i d R).card:ℝ) * ((exp F.t ^ 3)⁻¹ * R * C) ≤ 27 * 9^3 * R^4*C := by
  have hp := pos_of_mul_pos_left (zero_lt_one.trans_le hr) (exp_pos _).le
  exact (le_of_eq (by ring : ((belt F w i d R).card:ℝ) * ((exp F.t ^ 3)⁻¹ * R * C) =
    (belt F w i d R).card * (exp F.t ^ 3)⁻¹ * (R*C))).trans
      ((mul_le_mul_of_nonneg_right (volume hr w i d) (by positivity)).trans_eq (by ring))

def curve (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ) (z : Site) (t : ℝ) :=
  Source.Expansion.weighted F a w.u w.v z f g ω (F.pair w.u w.v z f ω / a^2) t /
    (F.mass f)^2

def total (F : Frame) (w : Window) (J : Site → ℝ) (i : Fin 3)
    (T : Site → ℝ → ℝ) (t : ℝ) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z * T z t

def band (F : Frame) (w : Window) (J : Site → ℝ)
    (i : Fin 3) (T : Site → ℝ → ℝ) (d R t : ℝ) :=
  ∑ z ∈ belt F w i d R, J z * coefficient F w.a w.L i z * T z t

variable {T : Site → ℝ → ℝ}

theorem weigh (hr : 1 ≤ R * exp F.t) (hj : ∀ z, |J z| ≤ 1)
    (hc : 0 ≤ C) (he : 0 ≤ E)
    (hu : ∀ z, useAt F w i d R z → Approx C E (T z)) :
    Approx (27*9^3*R^4*C) (27*9^3*R^4*E) (band F w J i T d R) := by
  classical
  refine Approx.mono (Approx.sum (belt F w i d R)
    (v := fun z t => J z * coefficient F w.a w.L i z * T z t) ?_)
      (volume_budget hr w i d hc) (volume_budget hr w i d he)
  intro z hz
  have hs := (Finset.mem_filter.mp hz).2
  have hv := weight_le hs (hj z)
  exact ((hu z hs).scale _).mono (mul_le_mul_of_nonneg_right hv hc)
    (mul_le_mul_of_nonneg_right hv he)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
