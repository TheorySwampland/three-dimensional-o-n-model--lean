module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the diagonal mass before applying the
integrated comparison. Both terms are paired with exactly
the same translated probability sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

variable {ρ : ℝ}

open Source.Insertion (singleMass)

def mass (F : Frame) (w : Window) (t s : ℝ) (c : Point 2) :=
  singleMass F w.u 0 (Single.field F w t s c) (Single.length t s c)

def Contact (F : Frame) (w : Window) (t s ρ A : ℝ) :=
  ∀ c : Point 2, ‖c‖ ≤ ρ → |mass F w t s c - mass F w t s 0| ≤ A

def point (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  Pole.sensor h t c 0 * mass F w t s 0

def estimate (F : Frame) (w : Window) (n h t s : ℝ) (c : Point 2) :=
  point F w h t s c + average h t (reference F w n t s) c

theorem contribution (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
    (hs : 0 < s) (c : Point 2) (h t : ℝ) :
    Integrable (fun y => Pole.sensor h t c y * observed F w t s c y) ∧
    Phase.test F w.L c * Phase.entry F w h t s c =
      Pole.sensor h t c 0 * (Phase.test F w.L c * mass F w t s c) +
        average h t (observed F w t s c) c := by
  obtain ⟨hi,he⟩ := Scalar.distribution hν hρ hA (Phase.window hw c).1
    (Phase.window hw c).2 (Phase.length t hs.le c) (Phase.sensor h t c) w.u
  have hm (y : Point 2) : Pole.sensor h t c y * observed F w t s c y =
      Phase.test F w.L c * (Pole.sensor h t c y * leg F w t s c y) := by unfold observed; ring
  unfold average
  simp_rw [hm]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,Phase.entry,he]
  unfold leg mass Single.field
  ring

theorem Comparison.pointwise (p : Comparison F w t s n v τ δ ε ρ B G H K)
    (h₁ : 0 < h) (he : exp t*h ≤ ρ) (ha : Contact F w t s ρ A)
    (c : Point 2) :
    |Pole.sensor h t c 0 * (Phase.test F w.L c * mass F w t s c) - point F w h t s c| ≤
      Pole.sensor h t c 0 * A := by
  rw [point,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ Pole.sensor h t c 0 from kernel_nonneg h₁ _)]
  by_cases h₀ : Pole.sensor h t c 0 = 0
  · simp only [h₀,zero_mul,le_refl]
  have hc := (Rim.near h₁ h₀).trans he
  rw [zero_add] at hc
  rw [open_test p.start p.width (exp_pos _).le
    (hc.trans (p.radius.2.trans p.width_pos)),one_mul]
  exact mul_le_mul_of_nonneg_left (ha c hc) (kernel_nonneg h₁ _)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
