module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Differential
import Mathlib.Tactic.Ring

/-! Transport an iterated complex derivative through a real linear or affine change of coordinates. The two directions may rotate by a common complex factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

def Change (A : E →L[ℝ] F) (a b : E) (u v : F) (c : ℂ) : Prop :=
  ∀ L : F →L[ℝ] ℂ, L (A a) + I * L (A b) = c * (L u + I * L v)

variable {A : E →L[ℝ] F} {u v p : F} {h : F → ℂ}

theorem Change.step_eq (H : Change A a b u v c) (hh : DifferentiableAt ℝ h (p + A x)) :
    step a b (fun z => h (p + A z)) x = c * step u v h (p + A x) := by
  have hd := hh.hasFDerivAt.comp x ((A.hasFDerivAt (x := x)).const_add p)
  simp only [Function.comp_def] at hd
  rw [step,step,hd.fderiv]
  exact H _

theorem Change.jet_eq (H : Change A a b u v c) (k : ℕ) (hh : ContDiffAt ℝ ∞ h (p + A x)) :
    jet a b k (fun z => h (p + A z)) x = c^k * jet u v k h (p + A x) := by
  induction k generalizing h with
  | zero => rw [jet_zero,jet_zero,pow_zero,one_mul]
  | succ k ih =>
    have he : step a b (fun z => h (p + A z)) =ᶠ[𝓝 x] fun z => c * step u v h (p + A z) := by
      have ht : Tendsto (fun z => p + A z) (𝓝 x) (𝓝 (p + A x)) :=
        (continuous_const.add A.continuous).tendsto x
      filter_upwards [ht.eventually ((hh.of_le (m := 1) (by simp)).eventually (by simp))]
        with z hz
      exact H.step_eq (hz.differentiableAt one_ne_zero)
    have hs := smooth_step u v hh
    rw [jet_last,jet_last,(congr_jet a b k he).eq_of_nhds,
      constant_mul a b k c (f := fun z => step u v h (p + A z)) (hs.comp x (contDiffAt_const.add A.contDiff.contDiffAt)),ih hs,
      pow_succ',mul_assoc]

theorem Change.linear (H : Change A a b u v c) (k : ℕ) (hh : ContDiffAt ℝ ∞ h (A x)) :
    jet a b k (fun z => h (A z)) x = c^k * jet u v k h (A x) := by
  simpa only [zero_add] using H.jet_eq k (p := 0) (x := x) (h := h) (by rwa [zero_add])

theorem scale_change (a b : E) (t : ℝ) :
    Change (t • (ContinuousLinearMap.id ℝ E)) a b a b t := by
  intro L
  simp only [_root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,
    Complex.real_smul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
