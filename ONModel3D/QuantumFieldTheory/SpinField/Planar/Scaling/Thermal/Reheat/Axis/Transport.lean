module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint

/-! On the heated family the gain is simply the original axial
profile at the dilation. The same gain transports every spectral
window, including windows testing its derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (line laplace laplace_ext axialSpectrum square)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ family S)

include hS hg hη hc hC hP

theorem positive (s : ℝ) : 0 < profile P (Real.exp s) :=
  (hg.orbit hη hc hC hS hP).strict.positive _ (Real.exp_pos _)

theorem energy : NeZero (axialSpectrum P) ∧ ∀ᵐ x ∂axialSpectrum P, 0 < x :=
  (physical hS hg hη hc hC hP).strict (strict (hg.orbit hη hc hC hS hP).strict)

theorem line_action (s : ℝ) {r : ℝ} (hr : 0 < r) :
    line P (Real.exp s*r) = profile P (Real.exp s) * line (action s P) r := by
  have hp := positive hS hg hη hc hC hP s
  obtain ⟨_,_,_,h⟩ := hP
  have he : profile (action s P) r = profile P (r * Real.exp s) / profile P (Real.exp s) :=
    h.profile_zoom hS hg hη hc (Real.exp_pos s) hp hr
  rw [mul_comm r,component _ hr,component _ (mul_pos (Real.exp_pos _) hr),eq_div_iff hp.ne'] at he
  linarith only [he]

theorem transported (s : ℝ) :
    (axialSpectrum P).map (fun x => Real.exp s * x) =
      ENNReal.ofReal (profile P (Real.exp s)) • axialSpectrum (action s P) := by
  have h := physical hS hg hη hc hC hP
  have k := physical hS hg hη hc hC (hg.action_mem hη hc hC hS hP s)
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  refine laplace_ext ?_ (Measure.ae_smul_measure k.energy _) ?_
    ((k.damp 1 one_pos).smul_measure ENNReal.ofReal_ne_top) ?_
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    exact h.energy.mono fun _ hx => mul_nonneg (Real.exp_pos _).le hx
  · rw [integrable_map_measure (g := fun x => Real.exp (-(1 * x))) (by fun_prop) hm.aemeasurable]
    simpa only [Function.comp_def,one_mul] using h.damp (Real.exp s) (Real.exp_pos _)
  intro r hr
  rw [laplace,integral_map (f := fun x => Real.exp (-(r*x))) hm.aemeasurable (by fun_prop),
    laplace,integral_smul_measure,ENNReal.toReal_ofReal (positive hS hg hη hc hC hP s).le,smul_eq_mul]
  have he := line_action hS hg hη hc hC hP s hr
  rw [← h.reads _ (mul_pos (Real.exp_pos s) hr),← k.reads _ hr] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [mul_left_comm,mul_assoc]

theorem square_action {w : ℝ → ℝ} (hw : Continuous w) (s u : ℝ) :
    square (axialSpectrum P) w (u+s) =
      profile P (Real.exp s) * square (axialSpectrum (action s P)) w u := by
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  let f := fun x => w (u + Real.log x)
  have hf : Measurable f := hw.measurable.comp (measurable_const.add Real.measurable_log)
  have he := integral_map (f := f) (μ := axialSpectrum P) hm.aemeasurable hf.aestronglyMeasurable
  rw [transported hS hg hη hc hC hP,integral_smul_measure,
    ENNReal.toReal_ofReal (positive hS hg hη hc hC hP s).le,smul_eq_mul] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [(energy hS hg hη hc hC hP).2] with x hx
  simp only [f,Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
