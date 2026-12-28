module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform

/-! The additive factor in the logarithmic axis density cancels
from the slope. Compactness of the heated family reduces continuity
of the reading to continuity of the initial past mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum square axialReading Spectrum Density Moment
  shift_past potential total axis reading_shift initialMass continuous_reading)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w : ℝ → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ family S)

def gain (P : FieldLaw 2) (s : ℝ) := 3*s + Real.log (profile P (Real.exp s))

def logDensity (w : ℝ → ℝ) (P : FieldLaw 2) := Equator.Rigid.profile (axialSpectrum P) w

include hS hg hη hc hC

theorem gain_continuous : Continuous (fun q : ↥(family S) × ℝ => gain q.1.val q.2) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  have ht : Continuous (fun q : ↥(family S) × ℝ => profile q.1.val (Real.exp q.2)) := by
    refine continuous_iff_seqContinuous.mpr fun u y hu => ?_
    exact hg.moving_profile hη hc hS (fun i => (u i).1.property)
      (tendsto_subtype_rng.mp hu.fst_nhds) (Real.exp_pos _) (fun _ => Real.exp_pos _)
      (Real.continuous_exp.comp continuous_snd |>.tendsto y |>.comp hu)
  exact (continuous_const.mul continuous_snd).add
    (ht.log fun q => (positive hS hg hη hc hC q.1.property _).ne')

include hP

theorem shift (hw : Spectrum (axialSpectrum P) w) (s u : ℝ) :
    logDensity w P (u+s) = gain P s + logDensity w (action s P) u := by
  have hp := positive hS hg hη hc hC hP s
  have he := square_action hS hg hη hc hC hP hw.smooth.continuous s u
  have hn : square (axialSpectrum (action s P)) w u ≠ 0 :=
    (pos_of_mul_pos_right ((hw.square_pos _).trans_eq he) hp.le).ne'
  rw [logDensity,Equator.Rigid.profile,he,Real.log_mul hp.ne' hn,
    gain,logDensity,Equator.Rigid.profile]
  ring

theorem shifted (hw : Spectrum (axialSpectrum P) w) (hd : Density (logDensity w P)) (s u : ℝ) :
    potential 0 (logDensity w P) (u+s) = gain P s + potential 0 (logDensity w (action s P)) u := by
  have he := (shift_past u s).integral_comp (measurableEmbedding_addRight s)
    (fun x => Real.exp (logDensity w P x))
  simp only [shift hS hg hη hc hC hP hw,Real.exp_add,integral_const_mul] at he
  have ht : total 0 (logDensity w P) (u+s) =
      Real.exp (gain P s) * total 0 (logDensity w (action s P)) u := by
    simpa only [total,zero_add] using he.symm
  have hn := pos_of_mul_pos_right ((hd.total_pos le_rfl _).trans_eq ht) (Real.exp_pos _).le
  rw [potential,ht,Real.log_mul (Real.exp_pos _).ne' hn.ne',Real.log_exp]
  rfl

theorem reading (hw : Spectrum (axialSpectrum P) w) (hd : Density (logDensity w P))
    (ρ : Measure ℝ) (s : ℝ) :
    axialReading ρ w (action s P) = axis ρ (axialSpectrum P) w 0 s := by
  apply reading_shift
  intro u
  have he := shifted hS hg hη hc hC hP hw hd s 0
  rw [zero_add] at he
  change potential 0 (logDensity w (action s P)) u - potential 0 (logDensity w (action s P)) 0 =
    potential 0 (logDensity w P) (s+u) - potential 0 (logDensity w P) s
  rw [add_comm s u,shifted hS hg hη hc hC hP hw hd s u,he]
  ring

omit hP in
theorem continuousOn_reading {ρ : Measure ℝ} (hm : Moment ρ)
    (hw : ∀ Y ∈ family S, Spectrum (axialSpectrum Y) w)
    (hd : ∀ Y ∈ family S, Density (logDensity w Y))
    (hi : ContinuousOn (initialMass w) (family S)) :
    ContinuousOn (axialReading ρ w) (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  refine continuous_reading (F := fun Y => potential 0 (logDensity w Y))
    hm (fun Y hY => (hd Y hY).regular le_rfl) ?_ 0
  have ht := hg.joint_action hη hc hC hS
  have hh := (hi.comp_continuous ht
    (fun q => hg.action_mem hη hc hC hS q.1.property q.2)).log
      (fun q => ((hd _ (hg.action_mem hη hc hC hS q.1.property q.2)).total_pos le_rfl 0).ne')
  refine ((gain_continuous hS hg hη hc hC).add hh).congr fun q => ?_
  simpa only [zero_add] using! (shifted hS hg hη hc hC q.1.property
    (hw _ q.1.property) (hd _ q.1.property) q.2 0).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
