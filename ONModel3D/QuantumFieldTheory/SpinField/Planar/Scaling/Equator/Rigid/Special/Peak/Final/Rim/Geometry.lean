module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the source radius is supported
in a remote shell, whereas the probability sensor is contained
in the translated central unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

theorem derivative (w : Window) (c y : Point 2) :
    fderiv ℝ (Single.window w c) y = fderiv ℝ (cut w.f) (y+c) := by
  exact fderiv_comp_add_right (𝕜 := ℝ) (f := cut w.f) (x := y) c

structure Data (F : Frame) (w : Window) (B E h t s : ℝ) (c : Point 2) : Prop where
  constant : Optics.Constants F.ν B
  light : Optics.At E s t c
  edge : Boundary.Shell w E
  far : 8000000 ≤ w.f
  small : h ∈ Ioc (0:ℝ) 1
  center : exp t*h ≤ 1
  offset : ‖c‖ ≤ 1

namespace Data

variable (a : Data F w B E h t s c)
include a

theorem distance (h₁ : fderiv ℝ (Single.window w c) x (c+x) ≠ 0)
    (h₂ : Pole.sensor h t c y ≠ 0) : 2000000 ≤ ‖x-y‖ := by
  rw [derivative] at h₁
  have hx := (a.edge.support a.light.center h₁).1
  have hy := (near a.small.1 h₂).trans a.center
  have hw := norm_sub_le (y+c) c
  rw [add_sub_cancel_right] at hw
  linarith only [hx,hy,a.far,a.offset,hw,norm_le_norm_add_norm_sub' x y]

theorem away : Dilation.Away w h t c := by
  intro y hy
  by_contra he
  have h₀ := a.distance hy he
  rw [sub_self,norm_zero] at h₀
  norm_num at h₀

theorem edge_bound :
    (∫ y, |Dilation.edge F (Single.window w c) (Single.length t s c) c y|) ≤
      Boundary.shellCost B E 6 * w.f^(-(1/4:ℝ)) := by
  have he : Dilation.edge F (Single.window w c) (Single.length t s c) c =
      Boundary.edge F w (Single.length t s c) c (fun y => c+y) := by
    funext y
    rw [Dilation.edge,derivative]
    rfl
  rw [he]
  refine Boundary.shell_estimate a.constant a.edge a.light.center a.light.radius
    (by norm_num : (0:ℝ) ≤ 6) (fun y hy => ?_)
  have hw := a.edge.one.trans a.edge.room
  linarith only [a.offset,norm_add_le c y,hy,hw,
    le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0)]

end Data

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
