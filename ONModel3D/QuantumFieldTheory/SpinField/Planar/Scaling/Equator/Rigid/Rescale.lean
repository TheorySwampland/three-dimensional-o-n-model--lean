module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Tactic.Ring

/-! No choice of scale convention for the spectrum remains. The
pushforward in energy and the probe gain are determined by the axial
two-point function. An additive term in the logarithm disappears in
the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit
open Selection.Speed (spacing)
open scoped ENNReal Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {σ τ ρ : Measure ℝ} {w : ℝ → ℝ} {η : ℝ}

open Classical in
def axialSpectrum (μ : FieldLaw 2) : Measure ℝ :=
  if h : ∃ σ, AxialMeasure σ μ then h.choose else 0

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : AxialMeasure (axialSpectrum μ) μ := by
  have h := (axialMeasure_exists hν hS hp hμ).exists
  rw [axialSpectrum, dite_eq_left h]
  exact h.choose_spec

theorem measure_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    (axialSpectrum μ).map (fun x => Real.exp s * x) =
      ENNReal.ofReal (gain p (spacing s) μ ^ 2) • axialSpectrum (timeAct p s μ) := by
  have h := physical hν hS hp hμ
  have k := physical hν hS hp (timeAct_mem hν hS hp hμ s)
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  refine laplace_ext ?_ (Measure.ae_smul_measure k.energy _) ?_
    ((k.damp 1 one_pos).smul_measure ENNReal.ofReal_ne_top) ?_
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    exact h.energy.mono fun _ hx => mul_nonneg (Real.exp_pos _).le hx
  · rw [integrable_map_measure (g := fun x => Real.exp (-(1 * x))) (by fun_prop) hm.aemeasurable]
    simpa only [Function.comp_def, one_mul] using h.damp (Real.exp s) (Real.exp_pos _)
  · intro r hr
    unfold laplace
    rw [integral_map (f := fun x => Real.exp (-(r * x))) hm.aemeasurable (by fun_prop), integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have he := line_timeAct hν hS hp hμ s hr
    rw [← h.reads _ (mul_pos (Real.exp_pos s) hr), ← k.reads _ hr] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only; rw [mul_left_comm, mul_assoc]

theorem square_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hw : Spectrum (axialSpectrum μ) w)
    (s u : ℝ) :
    square (axialSpectrum μ) w (u + s) = gain p (spacing s) μ ^ 2 *
      square (axialSpectrum (timeAct p s μ)) w u := by
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  let f := fun x => w (u + Real.log x)
  have hf : Measurable f :=
    hw.smooth.continuous.measurable.comp (measurable_const.add Real.measurable_log)
  have he := integral_map (f := f) (μ := axialSpectrum μ) hm.aemeasurable hf.aestronglyMeasurable
  rw [measure_timeAct hν hS hp hμ, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [hw.energy] with x hx
  simp only [f, Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp, add_assoc]

def logFactor (p : RealTest) (s : ℝ) (μ : FieldLaw 2) :=
  3 * s + Real.log (gain p (spacing s) μ ^ 2)

theorem profile_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hw : Spectrum (axialSpectrum μ) w)
    (s u : ℝ) :
    profile (axialSpectrum μ) w (u + s) = logFactor p s μ +
      profile (axialSpectrum (timeAct p s μ)) w u := by
  have hg := gain_pos hp (cluster_unit hν hS hp hμ).1 (spacing s)
  have hn : square (axialSpectrum (timeAct p s μ)) w u ≠ 0 := by
    intro he
    have hx := hw.square_pos (u + s)
    rw [square_timeAct hν hS hp hμ hw, he, mul_zero] at hx
    exact lt_irrefl _ hx
  rw [profile, square_timeAct hν hS hp hμ hw, Real.log_mul (pow_ne_zero _ hg.ne') hn,
    logFactor, profile]
  ring

theorem total_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hw : Spectrum (axialSpectrum μ) w)
    (s u : ℝ) :
    total 0 (profile (axialSpectrum μ) w) (u + s) = Real.exp (logFactor p s μ) *
      total 0 (profile (axialSpectrum (timeAct p s μ)) w) u := by
  have he := (shift_past u s).integral_comp (measurableEmbedding_addRight s)
    (fun x => Real.exp (profile (axialSpectrum μ) w x))
  simp only [profile_timeAct hν hS hp hμ hw, Real.exp_add, integral_const_mul] at he
  simpa only [total, zero_add] using he.symm

theorem potential_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hw : Spectrum (axialSpectrum μ) w)
    (hd : Density (profile (axialSpectrum μ) w)) (s u : ℝ) :
    potential 0 (profile (axialSpectrum μ) w) (u + s) = logFactor p s μ +
      potential 0 (profile (axialSpectrum (timeAct p s μ)) w) u := by
  have he := total_timeAct hν hS hp hμ hw s u
  have ht : 0 < total 0 (profile (axialSpectrum (timeAct p s μ)) w) u :=
    pos_of_mul_pos_right ((hd.total_pos le_rfl _).trans_eq he) (Real.exp_pos _).le
  rw [potential, he, Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp]
  rfl

def axialReading (ρ : Measure ℝ) (w : ℝ → ℝ) (μ : FieldLaw 2) :=
  axis ρ (axialSpectrum μ) w 0 0

theorem axialReading_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hw : Spectrum (axialSpectrum μ) w)
    (hd : Density (profile (axialSpectrum μ) w)) (ρ : Measure ℝ) (s : ℝ) :
    axialReading ρ w (timeAct p s μ) = axis ρ (axialSpectrum μ) w 0 s := by
  apply reading_shift
  intro u
  have he := potential_timeAct hν hS hp hμ hw hd s 0
  rw [zero_add] at he
  rw [add_comm s u, potential_timeAct hν hS hp hμ hw hd s u, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
