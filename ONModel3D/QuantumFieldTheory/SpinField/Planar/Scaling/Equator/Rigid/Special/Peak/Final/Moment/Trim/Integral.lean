module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate any real pointwise estimate through the same physical annulus. -/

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

variable {T : Site → ℝ} {d : ℝ}

def integral (F : Frame) (w : Window) (J : Site → ℝ) (i : Fin 3) (T : Site → ℝ) :=
  ∑ z ∈ box (F.extent w.L), J z * Source.Insertion.coefficient F w.a w.L i z * T z

theorem split (h : d ≤ R) :
    integral F w J i T = (∑ z ∈ belt F w i d R,
      J z * coefficient F w.a w.L i z * T z) +
      integral F w (early F d J) i T + integral F w (late F R J) i T :=
  decompose (F := F) (w := w) (T := fun z _ => T z) (J := J) (i := i) (t := 0) h

theorem integrate (hr : 1 ≤ R*exp F.t) (hj : ∀ z, |J z| ≤ 1) (hc : 0 ≤ C)
    (hu : ∀ z, useAt F w i d R z → |T z| ≤ C) :
    |∑ z ∈ belt F w i d R, J z * coefficient F w.a w.L i z * T z| ≤ 27*9^3*R^4*C := by
  classical
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => (exp F.t ^ 3)⁻¹*R*C) ?_).trans ?_)
  · intro z hz
    have hs := (Finset.mem_filter.mp hz).2
    rw [abs_mul]
    exact mul_le_mul (weight_le hs (hj z)) (hu z hs) (abs_nonneg _)
      ((abs_nonneg _).trans (weight_le hs (hj z)))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact volume_budget hr w i d hc

theorem reading_difference {f' ω' : Point 2 → ℝ} :
    reading F w a f ω J i - reading F w a f' ω' J i =
      integral F w J i (fun z => (F.pair w.u w.v z f ω-F.pair w.u w.v z f' ω')/a^2) := by
  simp only [reading,integral,sub_div,mul_sub,Finset.sum_sub_distrib]

theorem bounded (hr : 1 ≤ R*exp F.t) (hd : d ≤ R) (hj : ∀ z, |J z| ≤ 1)
    (hc : 0 ≤ C) (hu : ∀ z, useAt F w i d R z → |T z| ≤ C)
    (h₁ : |integral F w (early F d J) i T| ≤ D)
    (h₂ : |integral F w (late F R J) i T| ≤ E) :
    |integral F w J i T| ≤ 27*9^3*R^4*C + D + E := by
  rw [split hd]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (integrate hr hj hc hu) h₁)) h₂)

theorem nested (hd : d ≤ R) (F : Frame) (J : Site → ℝ) :
    early F d (early F R J) = early F d J := by
  funext z
  unfold early
  split
  · rename_i hz
    rw [ite_eq_left (hz.trans hd)]
  rfl

theorem void (R : ℝ) (F : Frame) (J : Site → ℝ) :
    late F R (early F R J) = 0 := by
  funext z
  unfold late early
  split
  · rename_i hz
    exact ite_eq_right (not_le.mpr hz)
  rfl

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
