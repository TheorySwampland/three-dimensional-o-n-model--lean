module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Adjustment.Motion
import Mathlib.Tactic.Ring

/-! Moving only the cutoff differentiates both a physical
source and its logarithmic variation by ordinary multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Source.Lattice (Window)
open Equator.Quiet.Profile (codim gain)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero cut_one cut_compact)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Adjustment

variable {F : Frame} {A : Observable} {u : ℝ} {c : Point 2} {W L a : Point 2 → ℝ} {w : Window}

variable {f g : ℝ → Point 2 → ℝ}

theorem magnetic (h : Curve f g) (hν : IsFreeBoundaryState betaChi F.ν)
    (hL : Continuous L) :
    Curve (fun t => F.source (f t) L) (fun t => F.source (g t) L) :=
  h.mask ((continuous_iff_continuousAt.mpr fun r =>
    (gain_hasDerivAt_exp hν F.t r).continuousAt).comp hL)

theorem perturb (h : Curve f g) (hν : IsFreeBoundaryState betaChi F.ν)
    (hL : Continuous L) (ha : Continuous a) :
    Curve (fun t => driveTest F (f t) L a) (fun t => driveTest F (g t) L a) := by
  have hc : Continuous (fun y => -codim F.ν (F.t+L y) * a y) :=
    ((continuous_codim hν).comp (continuous_const.add hL)).neg.mul ha
  have he (d : Point 2 → ℝ) : driveTest F d L a =
      fun y => d y * (-codim F.ν (F.t+L y) * a y) := by
    funext y
    simp only [driveTest,drive,Pi.mul_apply]
    ring
  simp only [he]
  exact h.mask hc

theorem fixed_slope (h : Curve f g) (t : ℝ) :
    Curve (fun _ => g t) (fun _ _ => 0) := by
  obtain ⟨K,hK,hk⟩ := h.compact
  exact ⟨(h.continuous_slope t).comp continuous_snd,continuous_const,fun _ _ =>
    hasDerivAt_const ..,K,hK,fun _ y hy => ⟨(hk t y hy).2,rfl⟩⟩

theorem no_overlap (F : Frame) {b : Point 2 → ℝ}
    (h : ∀ y, b y ≠ 0 → a y = 0) : driveTest F b L a = 0 := by
  funext y
  by_cases hb : b y = 0
  · simp [driveTest,drive,hb]
  simp [driveTest,h y hb]

theorem prepared (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (ha : IsBoundedObservable A)
    (h : Curve f g) (u t : ℝ) :
    Cross.Prepared F u A (f t) := by
  simpa only [zero_add] using Cross.Prepared.of_curve (Cross.translated h t) hρ hA ha u

end Adjustment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
