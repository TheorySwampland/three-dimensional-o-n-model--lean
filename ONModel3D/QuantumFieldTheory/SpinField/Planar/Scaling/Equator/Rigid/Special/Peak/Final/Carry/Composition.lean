module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compose a short special motion with the running chart.
Only the first short step needs a positive denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

theorem denominator_add (hp : 0 < denominator q z v) (u : ℝ) :
    denominator q (path q z v) u = denominator q z (u+v) / denominator q z v := by
  rw [denominator,quadratic_path,mul_div_assoc,path_dot,rate]
  field_simp
  unfold denominator
  ring

theorem path_add (hp : 0 < denominator q z v) (u : ℝ) :
    path q (path q z v) u = path q z (u+v) := by
  have hn : path q z v + (u * Source.quadratic (path q z v)) • q =
      (denominator q z v)⁻¹ • (z + ((u+v)*Source.quadratic z) • q) := by
    rw [quadratic_path,path,smul_add,smul_add,add_assoc,smul_smul,← add_smul,smul_smul]
    congr 2
    ring
  rw [path,denominator_add hp,hn,smul_smul,path]
  congr 1
  rw [inv_div,div_eq_mul_inv,mul_comm (denominator q z v),mul_assoc,
    mul_inv_cancel₀ hp.ne',mul_one]

theorem moved_length (hp : 0 < denominator q z v) (u : ℝ) :
    movingLength q u (path q z v) = movingLength q (u-v) z / denominator q z v := by
  rw [movingLength_eq,denominator_add hp,quadratic_path,← add_div,movingLength_eq,
    show -u+v = -(u-v) by ring]

theorem carried_length (t : ℝ) (hs : 0 < s) (hp : 0 < denominator (atPoint s x) z v)
    (u : ℝ) :
    lengthLog t s x (u-v) (chartScale t s x • z) =
      lengthLog t s x u (mapped t s x v z) + log (denominator (atPoint s x) z v) := by
  apply exp_injective
  rw [exp_add,exp_log hp,mapped,exp_scaled_length t hs,exp_scaled_length t hs,
    moved_length hp,mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem carried_sensor (t h : ℝ) (hs : 0 < s) (hp : 0 < denominator (atPoint s x) z v)
    (u : ℝ) :
    Source.Lattice.direction t s h x (u-v) (chartScale t s x • z) =
      Source.Lattice.direction t s h x u (mapped t s x v z) := by
  simp only [Source.Lattice.direction,pushed,mapped,inv_smul_smul₀ (chartScale_pos t hs x).ne',
    path_add hp,show -u+v = -(u-v) by ring]

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
