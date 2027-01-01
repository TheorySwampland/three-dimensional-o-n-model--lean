module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the centered numerator into a short range, an annulus and the part beyond the last marked ball. -/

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

def early (F : Frame) (d : ℝ) (J : Site → ℝ) (z : Site) :=
  if ‖F.position z‖ ≤ d then J z else 0

def late (F : Frame) (R : ℝ) (J : Site → ℝ) (z : Site) :=
  if R < ‖F.position z‖ then J z else 0

theorem formula :
    weighted F w a f ω J i g t =
      total F w J i (curve F w a f ω g) t := by
  simp only [total,weighted,change,reading,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [curve,Source.Expansion.weighted,Source.Expansion.response,partition]
  ring

variable {T : Site → ℝ → ℝ}

theorem decompose (hd : d ≤ R) :
    total F w J i T t = band F w J i T d R t +
      total F w (early F d J) i T t + total F w (late F R J) i T t := by
  classical
  simp only [total,band,belt,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : coefficient F w.a w.L i z = 0
  · simp [hz,useAt]
  rcases le_or_gt ‖F.position z‖ d with h|h
  · simp [early,late,useAt,h,not_lt.mpr (h.trans hd),not_lt.mpr h]
  rcases le_or_gt ‖F.position z‖ R with k|k
  · simp [early,late,useAt,h,k,hz,not_le.mpr h,not_lt.mpr k]
  simp [early,late,useAt,k,not_le.mpr h,not_le.mpr k]

theorem attach (hd : d ≤ R) (hb : Approx C E (band F w J i T d R))
    (hs : ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (early F d J) i T t| ≤ D)
    (hl : ∀ t ∈ Icc (0:ℝ) (1/2), |total F w (late F R J) i T t| ≤ D') :
    Approx C (E+D+D') (total F w J i T) := by
  obtain ⟨k,hk,he⟩ := hb
  refine ⟨k,hk,fun t ht => ?_⟩
  rw [decompose hd,← sub_sub,← sub_sub]
  exact (abs_sub ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add (he t ht) (hs t ht))) (hl t ht))

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
