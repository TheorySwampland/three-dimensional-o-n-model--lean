module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Unit
import Mathlib.Tactic.Ring

/-! The unit step of the terminal map gives its doubling at every distance,
because dilations rescale the physical heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open Filter StatisticalMechanics NonGaussian MeasureTheory
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le localNet origin)
open Equator.Plane.Bridge (Config)
open Selection.Threshold (Fiber level)
open Thermal.Exclusion.Detection.Mixing (multiplier)
open Thermal.Exclusion.Delete.Exterior (Motion)
open Thermal.Exclusion.Delete.Exterior.Motion (Plates)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology

section Abstract

variable {P : Fiber} [CompleteSpace P.E] {S : Motion P}

theorem terminal_scale {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (x : P.E) :
    S.L a (S.terminal s x) = S.terminal (a*s) x := by
  change S.L a (S.L (2*s) (S.J (S.H (S.J x)))) = S.L (2*(a*s)) (S.J (S.H (S.J x)))
  rw [S.product a ha (2*s) (mul_pos two_pos hs)]
  congr 2
  ring

/-- The terminal map doubles its distance by the rescaled heat. -/
theorem terminal_double {F : Type*} (j : P.E → F) (A : ℝ → F → F) (V : ℝ → F → F)
    (hu : S.UnitStep) (hH : ∀ x, j (S.H x) = A 1 (j x))
    (hL : ∀ s > (0:ℝ), ∀ x, j (S.L s x) = V s (j x))
    (hV : ∀ s > (0:ℝ), ∀ y, V s (A 1 y) = A s (V s y))
    {s : ℝ} (hs : 0 < s) {e : ℝ} {x : P.E} (hx : x ∈ level P.heat e) :
    j (S.terminal (2*s) (multiplier 1 e • x)) = A s (j (S.terminal s x)) := by
  have h₁ := terminal_scale (S := S) hs two_pos (multiplier 1 e • x)
  have h₂ := terminal_scale (S := S) hs one_pos x
  rw [mul_one] at h₂
  rw [mul_comm 2 s,← h₁,← hu e x hx,hL s hs,hH,hV s hs,← hL s hs,h₂]

end Abstract

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (hj : Realizes (Reality.plane hν (nested_le U hW) ht) P j)
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i:ℝ) / Real.exp (t i)) U (𝓝 1))

include hN in
/-- Plates of the physical frame from the unit step, physical heat at unit
time and the dilations of the physical net. -/
theorem frame_plates_of_unit [CompleteSpace P.E] {S : Motion P}
    (hc : ∀ D, IsOpen D → D.Nonempty →
      Cyclic (localNet hν (nested_le U hW) ht D) (origin hν (nested_le U hW) ht))
    {G : UniqueCFT.Modular.Inclusion.Ground (Hilbert hν (nested_le U hW) ht)}
    {V : ℝ → UniqueCFT.Geometry.Wedge.Motion (Hilbert hν (nested_le U hW) ht)}
    (hd : Dilates G (Recovery.Plane.Cone.Physical.translation hν hW ht) V) (hu : S.UnitStep)
    (hH : ∀ x, j (S.H x) = Plane.time hν (nested_le U hW) ht (((1:ℝ):ℂ)*Complex.I) (j x))
    (hL : ∀ s > (0:ℝ), ∀ x, j (S.L s x) = V (Real.log s) (j x)) :
    Plates (frame hν hW ht hj) S N :=
  frame_plates hν hW ht hj hN hc fun _ hs _ _ hx => terminal_double j
    (fun s => Plane.time hν (nested_le U hW) ht ((s:ℂ)*Complex.I)) (fun s => V (Real.log s))
    hu hH hL (fun _ hs y => hd.heat hν hW ht hs y) hs hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
