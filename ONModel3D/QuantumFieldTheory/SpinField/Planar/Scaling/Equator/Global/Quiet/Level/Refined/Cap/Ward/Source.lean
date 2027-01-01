module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Turn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Represent the normalized compact generators by fourth-moment
readings. The fourth moment before normalization is unchanged by
the spatial shift and the admissible Euclidean rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project)
open Planar.Recovery.Strong.Magnetic (info)
open Scalar (Test)
open scoped Topology ENNReal

variable {Q : FieldLaw 2} {c Δ r θ : ℝ} (d : Scalar.Law Q c Δ)

include d in
theorem integrable_exp (a : Test Q c) :
    MemLp (fun ω => exp (Level.value c a.f ω)) 4 Q.toMeasure := by
  have hp : Collision.Window ((2:ℝ) • a.f) :=
    ⟨a.support.smul_left (f := fun _ => (2:ℝ)),
      fun x => mul_nonneg two_pos.le (a.positive x)⟩
  have h := (memLp_two_iff_integrable_sq (d.mem hp).aestronglyMeasurable).mp (d.mem hp)
  refine (integrable_norm_rpow_iff a.finite.aestronglyMeasurable
    (by norm_num) (by norm_num)).mp ?_
  refine h.congr (.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,abs_exp,Real.rpow_ofNat,value_smul,
    two_mul,exp_add]
  ring

def raw (a : Test Q c) : Fourth Q := (integrable_exp d a).toLp _

theorem raw_ae (a : Test Q c) :
    ⇑(raw d a) =ᵐ[Q.toMeasure] fun ω => exp (Level.value c a.f ω) :=
  (integrable_exp d a).coeFn_toLp

def input (a : Test Q c) : Fourth Q := ‖a.wave‖⁻¹ • raw d a

theorem input_ae (a : Test Q c) :
    ⇑(input d a) =ᵐ[Q.toMeasure] fun ω => ‖a.wave‖⁻¹ * exp (Level.value c a.f ω) := by
  filter_upwards [Lp.coeFn_smul ‖a.wave‖⁻¹ (raw d a),raw_ae d a] with ω h h'
  rw [input,h,Pi.smul_apply,smul_eq_mul,h']

theorem input_mem (a : Test Q c) (h : ∀ x ∈ tsupport ⇑a.f, 2*r < x 0) :
    input d a ∈ supported Q r := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  have hm : Measurable[Planar.Recovery.Strong.Magnetic.info (above (2*r))] (Level.value c a.f) :=
    a.measurable (fun _ hx => h _ hx)
  exact (measurable_const.mul (continuous_exp.measurable.comp hm)).stronglyMeasurable
    |>.aestronglyMeasurable.congr (input_ae d a).symm

theorem raw_wave (a : Test Q c) : wave Q (raw d a) = a.wave := by
  change project Q ((Complex.ofRealCLM.compLpL 2 Q.toMeasure) (lower Q (raw d a))) =
    project Q (Level.lift a.finite)
  refine congrArg (project Q) (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (lower Q (raw d a)),lower_ae (raw d a),
    raw_ae d a,lift_ae a.finite] with ω h h₁ h₂ h₃
  rw [h,h₁,h₂,h₃]
  rfl

theorem input_wave (a : Test Q c) :
    wave Q (input d a) = ((‖a.wave‖⁻¹:ℝ):ℂ) • a.wave := by
  rw [input,map_smul,raw_wave]
  exact (Complex.coe_smul ‖a.wave‖⁻¹ a.wave).symm

theorem raw_turn (b : Test Q c) (w : ℂ) (h : b.Good θ) :
    ‖raw d (Arc.point b d w θ)‖ = ‖raw d b‖ := by
  let k := (Disk.shiftKeeps d.conformal (-w)).symm
  have hm := (d.tilts θ).comp k.preserving
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (raw_ae d b),
    ← eLpNorm_comp_measurePreserving (integrable_exp d b).aestronglyMeasurable hm]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ((raw_ae d _).trans (.of_forall fun ω => ?_)))
  rw [Arc.point_eq h]
  change exp (Level.value c (Relocate.shift (-w) (b.turn d.tilts h).f) ω) = _
  rw [Test.shift_value]
  change exp (Level.value c (b.rotated θ) _) = _
  rw [Test.rotated_value]
  rfl

theorem input_norm (b : Test Q c) (w : ℂ) (h : b.Good θ)
    (hx : 1 ≤ ‖(Arc.point b d w θ).wave‖) :
    ‖input d (Arc.point b d w θ)‖ ≤ ‖raw d b‖ := by
  rw [input,norm_smul,Real.norm_of_nonneg (by positivity),raw_turn d b w h]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
