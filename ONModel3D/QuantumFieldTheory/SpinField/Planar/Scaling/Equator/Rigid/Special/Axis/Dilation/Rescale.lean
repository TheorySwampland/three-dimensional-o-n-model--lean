module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
public import UniqueCFT.Conformal.Spectrum.Unique
import Mathlib.Tactic.Positivity

/-! A dilation rescales the physical time also in the upper half-plane. In
particular it maps physical heat to physical heat of the rescaled duration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open Filter MeasureTheory StatisticalMechanics NonGaussian
open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open Equator.Loop.Time
open Light.Plane (Hilbert nested nested_le time)
open Recovery.Plane.Cone.Physical (translation translation_time)

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A contraction that rescales the real flow rescales its continuation. -/
theorem axis_rescale {A : TubeAxis E} (V : E →L[ℂ] E) (hV : ∀ x, ‖V x‖ ≤ ‖x‖) {a : ℝ} (ha : 0 < a)
    (h : ∀ (t : ℝ) x, V (A.act t x) = A.act ((a*t:ℝ):ℂ) (V x)) {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    V (A.act z x) = A.act (a*z) (V x) := by
  have him (w : ℂ) : ((a:ℂ)*w).im = a*w.im := by simp
  have hg : UpperBound (fun w => A.act (a*w) (V x)) ‖V x‖ := by
    refine ⟨?_,?_,fun w hw => ?_⟩
    · refine (A.upper (V x)).hol.comp (by fun_prop) fun w hw => ?_
      change 0 < ((a:ℂ)*w).im
      rw [him]
      exact mul_pos ha hw
    · refine (A.upper (V x)).cont.comp (by fun_prop) fun w hw => ?_
      change 0 ≤ ((a:ℂ)*w).im
      rw [him]
      exact mul_nonneg ha.le hw
    · refine (A.upper (V x)).bound _ ?_
      rw [him]
      exact mul_nonneg ha.le hw
  refine ((A.upper x).map V hV).unique hg (fun t => ?_) hz
  rw [h,Complex.ofReal_mul]

end Abstract

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {G : Ground (Hilbert hν (nested_le U hW) ht)} {V : ℝ → Motion (Hilbert hν (nested_le U hW) ht)}

/-- The dilation of the physical net rescales complex time. -/
theorem Dilates.time (h : Dilates G (translation hν hW ht) V) (r : ℝ) {z : ℂ} (hz : 0 ≤ z.im)
    (x : Hilbert hν (nested_le U hW) ht) :
    V r (Light.Plane.time hν (nested_le U hW) ht z x) =
      Light.Plane.time hν (nested_le U hW) ht (Real.exp r * z) (V r x) := by
  refine axis_rescale (A := Lower.Surface.clockAxis hν (nested_le U hW) ht)
    (V r).toContinuousLinearEquiv.toContinuousLinearMap (fun x => ((V r).norm_map x).le)
    (Real.exp_pos r) (fun s x => ?_) hz x
  have hs := h.translate r (Lower.Surface.slice s 0) x
  have he : Real.exp r • Lower.Surface.slice s 0 = Lower.Surface.slice (Real.exp r * s) 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Real.exp r * (0-s) = 0 - Real.exp r * s
      ring
    · exact mul_zero _
    · change Real.exp r * (0+s) = 0 + Real.exp r * s
      ring
  rw [he,translation_time,translation_time] at hs
  exact hs

/-- Physical heat of unit duration becomes heat of duration s. -/
theorem Dilates.heat (h : Dilates G (translation hν hW ht) V) {s : ℝ} (hs : 0 < s)
    (x : Hilbert hν (nested_le U hW) ht) :
    V (Real.log s) (Light.Plane.time hν (nested_le U hW) ht (((1:ℝ):ℂ)*Complex.I) x) =
      Light.Plane.time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) (V (Real.log s) x) := by
  rw [h.time hν hW ht (Real.log s) (by simp),Real.exp_log hs,Complex.ofReal_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
