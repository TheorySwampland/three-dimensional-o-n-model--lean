module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the derivative bounds and the difference estimate to
the actual logarithmic profiles with a common spatial truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

open scoped BoundedContinuousFunction
open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Final.Moment (Test ShortShape ShortDirections shrink)
variable {b : ℝ} {F : Frame} {w : Window} {B D H : ℝ} {p : Point 2}

def measured (F : Frame) (w : Window) (t u s ℓ A : ℝ) (x : Point 2)
    (g : Point 2 →ᵇ ℝ) (i : Fin 3) (v : Point 2) :=
  Final.Moment.read F (shrink w ℓ) (lengthLog t s (x+A • v) u) g i

theorem measured_eq (hl : 0 < ℓ) (hb : 0 < b) (t u s A : ℝ)
    (x : Point 2) (g : Point 2 →ᵇ ℝ) (i : Fin 3) :
    measured F w t u b ℓ A x g i =
      frozen (path F w t u (s*ℓ^2) ℓ A x g i) (gap s b ℓ) := by
  funext v
  rw [measured,frozen,path]
  refine congrArg (fun f => Final.Moment.read F (shrink w ℓ) f g i) ?_
  funext y
  have he : b*ℓ^2 = s*ℓ^2 + gap s b ℓ/10000 := by unfold gap; ring
  rw [← physical hl hb t u A x y v,he,move]
  simp

namespace Settings

variable (e : Settings t u s ℓ A x)
include e

theorem bound (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Budget value 8 4 D) (hD : 1 ≤ D) (hl : D ≤ ℓ)
    (h : Price F w B p D H ℓ) (g : Point 2 →ᵇ ℝ) (hg : Test B p g) (i : Fin 3)
    (j : ℕ) (hj : j ≤ 6) (V : Fin j → Point 2) (hv : ∀ i, ‖V i‖ ≤ 1) :
    |iteratedFDeriv ℝ j (measured F w t u s ℓ A x g i) 0 V| ≤ H := by
  rw [measured_eq e.wide e.positive t u s,derivative (smooth hν hρ hA e.wide ..)]
  have h₀ : gap s s ℓ = 0 := by simp [gap]
  rw [h₀]
  exact e.path_estimate ⟨e.positive.le,le_rfl⟩ hB hd hD hl h g hg i 0
    ⟨h₀.le,le_rfl⟩ _ (by omega) _ fun k => by simp [Prod.norm_def,hv k]

theorem difference (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hb : b ∈ Ioc (0:ℝ) s)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Budget value 8 4 D) (hD : 1 ≤ D) (hl : D ≤ ℓ)
    (h : Price F w B p D H ℓ) (g : Point 2 →ᵇ ℝ) (hg : Test B p g) (i : Fin 3)
    (j : ℕ) (hj : j ≤ 6) (V : Fin j → Point 2) (hv : ∀ i, ‖V i‖ ≤ 1) :
    |iteratedFDeriv ℝ j (measured F w t u s ℓ A x g i) 0 V -
      iteratedFDeriv ℝ j (measured F w t u b ℓ A x g i) 0 V| ≤ H*(10000*s*ℓ^2) := by
  have h₀ : gap s s ℓ = 0 := by simp [gap]
  have hp : gap s b ℓ ≤ 0 := by
    unfold gap
    linarith only [mul_le_mul_of_nonneg_right hb.2 (sq_nonneg ℓ)]
  have hh := smooth (w := w) hν hρ hA e.wide t u (s*ℓ^2) A x g i
  have hn := (abs_nonneg _).trans (e.bound hν hρ hA hB hd hD hl h g hg i j hj V hv)
  rw [measured_eq e.wide e.positive t u s,h₀,measured_eq e.wide hb.1 t u s]
  refine (compare hh hp V hv (fun z hz W hW => e.path_estimate ⟨hb.1.le,hb.2⟩
    hB hd hD hl h g hg i z hz _ (by omega) W hW)).trans
      (mul_le_mul_of_nonneg_left ?_ hn)
  unfold gap
  linarith only [mul_nonneg hb.1.le (sq_nonneg ℓ)]

end Settings

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
