module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Neighborhood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Regular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On the truncated law the parameter path admits a common bound
through order seven. Apply it to each derivative of the same
weighted read on the full curvature segment. -/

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

def Price (F : Frame) (w : Window) (B : ℝ) (p : Point 2) (D H ℓ : ℝ) :=
  ∀ Ω : Directions → Point 2 → ℝ, ContDiff ℝ ∞ (Function.uncurry Ω) →
    (∀ v, ‖v‖ ≤ 1 → ShortShape B ℓ (Ω v)) → ShortDirections D B ℓ Ω →
    ∀ g : Point 2 →ᵇ ℝ, Test B p g → ∀ i (j : ℕ), j ≤ 7 →
    ∀ V : Fin j → Directions, (∀ i, ‖V i‖ ≤ 1) →
      |iteratedFDeriv ℝ j (fun v => Final.Moment.read F (shrink w ℓ) (Ω v) g i) 0 V| ≤ H

def path (F : Frame) (w : Window) (t u a ℓ A : ℝ) (x : Point 2)
    (g : Point 2 →ᵇ ℝ) (i : Fin 3) (v : Directions) :=
  Final.Moment.read F (shrink w ℓ) (family t u a ℓ A x v) g i

theorem smooth (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hl : 0 < ℓ)
    (t u a A : ℝ) (x : Point 2) (g : Point 2 →ᵇ ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (path F w t u a ℓ A x g i) :=
  Final.Moment.smooth_fixed F (shrink w ℓ) hν hρ hA hl (family_smooth t u a ℓ A x) g i

structure Settings (t u s ℓ A : ℝ) (x : Point 2) : Prop where
  upper : s*ℓ^2 ≤ 1/10000
  positive : 0 < s
  time : t ∈ Icc (0:ℝ) 1
  motion : u ∈ Icc (0:ℝ) 1
  large : 10 ≤ ℓ
  side : A ∈ Icc (0:ℝ) 1
  position : ‖x‖ ≤ ℓ

def gap (s b ℓ : ℝ) := 10000*(b*ℓ^2-s*ℓ^2)

namespace Settings

variable (e : Settings t u s ℓ A x)
include e

theorem wide : 0 < ℓ := lt_of_lt_of_le (by norm_num) e.large

theorem shifted (hb : b ∈ Icc (0:ℝ) s) {c : ℝ} (hc : c ∈ Icc (gap s b ℓ) 0) :
    Neighborhood t u (s*ℓ^2+c/10000) ℓ A x := by
  refine ⟨e.time,e.motion,?_,e.large,e.side,e.position⟩
  have he := hc.1
  unfold gap at he
  rw [abs_le]
  constructor <;> linarith only [he,hc.2,e.upper,mul_nonneg hb.1 (sq_nonneg ℓ)]

theorem path_estimate (hb : b ∈ Icc (0:ℝ) s)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Budget value 8 4 D) (hD : 1 ≤ D) (hl : D ≤ ℓ)
    (h : Price F w B p D H ℓ) (g : Point 2 →ᵇ ℝ) (hg : Test B p g) (i : Fin 3)
    (c : ℝ) (hc : c ∈ Icc (gap s b ℓ) 0) (j : ℕ) (hj : j ≤ 7)
    (V : Fin j → Directions) (hv : ∀ i, ‖V i‖ ≤ 1) :
    |iteratedFDeriv ℝ j (path F w t u (s*ℓ^2) ℓ A x g i) (0,c) V| ≤ H := by
  obtain ⟨hs,ht⟩ := (e.shifted hb hc).short hB hd hD hl
  have hh := h _ (family_smooth ..) hs ht g hg i j hj V hv
  have he : path F w t u (s*ℓ^2+c/10000) ℓ A x g i =
      fun v => path F w t u (s*ℓ^2) ℓ A x g i ((0,c)+v) := by
    funext v
    rw [path,path]
    exact congrArg (fun y => Final.Moment.read F (shrink w ℓ) y g i)
      (funext fun y => move t u _ ℓ A x y v c)
  change |iteratedFDeriv ℝ j (path F w t u (s*ℓ^2+c/10000) ℓ A x g i) 0 V| ≤ H at hh
  rw [he,iteratedFDeriv_comp_add_left,add_zero] at hh
  exact hh

end Settings

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
