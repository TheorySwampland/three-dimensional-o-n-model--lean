module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restrict the radial step to the intrinsic low coordinates.
The distortion of this coordinate system enters only once,
regardless of how many small dilations the block contains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

def motion (n : ℕ) : U →L[ℝ] U :=
  m.π.comp ((m.t^n).comp m.i)

theorem motion_read (n : ℕ) (x : U) : m.i (motion m n x) = (m.t^n) (m.i x) := by
  have h₀ := mul_pos m.positive h.radius
  have hc (y : H) : m.i (m.π (m.t y)) = m.t (m.i (m.π y)) := by
    have he := m.split.commute y
    rw [_root_.smul_apply,map_smul,_root_.smul_apply] at he
    exact smul_right_injective H h₀.ne' he
  induction n with
  | zero =>
    change m.i (m.π ((m.t^0) (m.i x))) = _
    rw [pow_zero]
    change m.i (m.π (m.i x)) = m.i x
    rw [m.retract]
  | succ n ih =>
    change m.i (m.π ((m.t^(n+1)) (m.i x))) = _
    rw [pow_succ',mul_apply_eq_comp,hc]
    exact congrArg m.t ih

theorem motion_lower (n : ℕ) (x : U) :
    ‖m.i x‖ ≤ (m.α * (m.a*γ))^n * ‖m.i (motion m n x)‖ := by
  have ha := mul_pos m.positive h.radius
  have hα := m.split.back.1
  have hu (j : ℕ) :
      ‖m.i (motion m j x)‖ ≤ m.α * (m.a*γ) * ‖m.i (motion m (j+1) x)‖ := by
    have he := m.split.low ((m.t^j) (m.i x))
    change ‖m.i (motion m j x)‖ ≤ m.α * ‖(m.a*γ) • m.t (m.i (motion m j x))‖ at he
    rw [norm_smul,Real.norm_of_nonneg ha.le,← mul_assoc,motion_read] at he
    rw [motion_read,motion_read,pow_succ']
    exact he
  induction n with
  | zero => rw [motion_read,pow_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    refine ih.trans ((mul_le_mul_of_nonneg_left (hu n) (by positivity)).trans_eq ?_)
    rw [pow_succ,mul_assoc (_^n)]

theorem propagation :
    ∃ C ≥ (0:ℝ), ∀ n, ∃ L : U ≃L[ℝ] U, (∀ x, m.i (L x) = (m.t^n) (m.i x)) ∧
      ∀ x, ‖L.symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖ := by
  let _ : FiniteDimensional ℝ U := m.finite
  have hk (x : U) : ‖x‖ ≤ ‖m.π‖ * ‖m.i x‖ := by
    simpa only [m.retract] using m.π.le_opNorm (m.i x)
  refine ⟨‖m.π‖*‖m.i‖,by positivity,fun n => ?_⟩
  have hi : Function.Injective (motion m n).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    change motion m n x = 0 at hx
    have hl := motion_lower m n x
    rw [hx,map_zero,norm_zero,mul_zero] at hl
    exact m.injective ((norm_le_zero_iff.mp hl).trans (map_zero _).symm)
  let L := (LinearEquiv.ofBijective (motion m n).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨L,motion_read m n,fun x => ?_⟩
  have hl := motion_lower m n (L.symm x)
  rw [show motion m n (L.symm x) = x from L.apply_symm_apply _] at hl
  have ha := mul_pos m.positive h.radius
  have hα := m.split.back.1
  exact (hk _).trans ((mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (m.i.le_opNorm x) (by positivity)))
    (by positivity : 0 ≤ ‖m.π‖)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
