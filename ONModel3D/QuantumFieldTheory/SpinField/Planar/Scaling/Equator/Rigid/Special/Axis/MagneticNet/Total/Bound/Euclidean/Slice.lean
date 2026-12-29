module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Euclidean.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
import Mathlib.MeasureTheory.Group.Integral

/-! Real translations of a slice change only its temporal test. The
real boundary chain is a product of these translated slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory QFTInfra.WightmanAxiom
open Probe (Clock Slice Traces chain level_pos realConjugate)
open Recovery.Plane (space vacuum)
open scoped Topology

def shiftSlice (s : ℝ) (w : Slice) : Slice :=
  ⟨w.b, fun t => w.temporal (t-s), w.smooth.comp (contDiff_id.sub contDiff_const),
    w.compact.comp_homeomorph (Homeomorph.subRight s)⟩

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

theorem shiftSlice_pulse (s : ℝ) (w : Slice) {c : ℝ} (hc : 0 < c) :
    T.pulseWindow H (shiftSlice s w) hc = realConjugate C s (T.pulseWindow H w hc) := by
  simp only [Traces.pulseWindow, ← H.average_translate]
  apply ContinuousLinearMap.ext
  intro x
  simp only [Probe.average_apply]
  let B := T.op w.b hc
  refine (integral_add_right_eq_self (fun t : ℝ =>
    w.temporal (t-s) • (C (t : ℂ) * B * C (-(t : ℂ))) x) s).symm.trans ?_
  refine integral_congr_ae (.of_forall fun t => ?_)
  change w.temporal (t+s-s) • (C ((t+s : ℝ) : ℂ) * B * C (-((t+s : ℝ) : ℂ))) x =
    w.temporal t • (C (t : ℂ) * (C (s : ℂ) * B * C (-(s : ℂ))) * C (-(t : ℂ))) x
  have h₁ : C ((t+s : ℝ) : ℂ) = C (t : ℂ) * C (s : ℂ) := by
    rw [Complex.ofReal_add, H.add (by simp) (by simp)]
  have h₂ : C (-((t+s : ℝ) : ℂ)) = C (-(s : ℂ)) * C (-(t : ℂ)) := by
    rw [Complex.ofReal_add, neg_add_rev, H.add (by simp) (by simp)]
  simp only [add_sub_cancel_right, h₁, h₂, mul_assoc]

theorem ray_slice_real {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (n : ℕ) (s : ℝ) :
    chain C (vacuum Q) k (fun i => (s : ℂ) * (d i : ℂ)) (fun i => T.pulseWindow H (w i) (level_pos n)) =
      T.productWindow H n (List.ofFn fun i => shiftSlice (chainTime s d i) (w i)) (vacuum Q) := by
  rw [ray_chain_real H, Traces.productWindow, List.map_ofFn]
  simp only [Function.comp_def, shiftSlice_pulse T H]

theorem ray_slice_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Slice, Tendsto (fun n => T.productWindow H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Slice.entry)))))
    {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (s : ℝ) :
    ∃ x : E, Tendsto (fun n =>
      chain C (vacuum Q) k (fun i => (s : ℂ) * (d i : ℂ))
        (fun i => T.pulseWindow H (w i) (level_pos n))) atTop (𝓝 (I x)) := by
  let w' := List.ofFn fun i => shiftSlice (chainTime s d i) (w i)
  exact ⟨A.vector (w'.map Slice.entry),
    (hI w').congr fun n => (ray_slice_real T H w d n s).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
