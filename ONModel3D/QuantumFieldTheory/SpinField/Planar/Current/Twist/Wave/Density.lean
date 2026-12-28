module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Angle

/-! Identification of the uniform directed-current ratio with the
actual zero-field pressure on the dyadic cubic torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open MeasureTheory Filter StatisticalMechanics Susceptibility NonGaussian Threshold
open PhaseDiagram.Threshold (Cube Side project)
open FixedCenter.Large (uniform)
open FixedCenter.Large.Plane (charge tablePartition tableWeight)
open Pressure (cubePartition cubeGain)
open scoped Topology

def size (k : ℕ) : Side :=
  ⟨2^(k+2),by rw [pow_succ]; exact even_two.mul_left _,
    Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k+2 by omega)⟩

theorem size_tendsto : Tendsto size atTop atTop := by
  refine tendsto_atTop.mpr fun L => ?_
  filter_upwards [eventually_ge_atTop L.val] with k hk
  change L.val ≤ 2^(k+2)
  exact (hk.trans (Nat.le_add_right _ 2)).trans (Nat.lt_two_pow_self (n := k+2)).le

theorem zero_field {V E : Type} [Fintype V] [Fintype E]
    (G : Bridge.Graph V E) (b : E → ℝ) :
    Ray.tilt G.left G.right G.coupling 0 b =
      Imaginary.total G.charge G.coupling b 1 /
      PhaseDiagram.XY.partition G.charge G.coupling 1 := by
  rw [Ray.tilt,Imaginary.total_one]
  simp only [tablePartition,tableWeight,PhaseDiagram.XY.partition,PhaseDiagram.XY.angleWeight,
    Fintype.sum_sum_type,charge,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem cube_eq (k : ℕ) (t : ℝ) :
    cubePartition betaChi (N := 2) 0 1 0 t k =
      Ray.tilt (network (size k)).left (network (size k)).right
        (network (size k)).coupling 0 (fun e => t * uniform e) *
      cubePartition betaChi (N := 2) 0 1 0 0 k := by
  rw [Pressure.integral_ratio betaChi_pos.le Ray.axes le_rfl,
    Pressure.integral_ratio betaChi_pos.le Ray.axes le_rfl]
  simp only [Pressure.ratio,Ray.ratio_eq,integral_const_mul]
  have hz : Ray.tilt Prod.fst (FixedCenter.Large.target (PhaseDiagram.dyadicProjection k))
      (fun _ => betaChi) (fun _ => 0) (fun e => 0 * uniform e) = 1 := by
    have he : Sum.elim (fun e : PhaseDiagram.DyadicTorus k × Fin 3 => 0 * uniform e)
        (0 : PhaseDiagram.DyadicTorus k → ℝ) = 0 := by
      funext e
      cases e <;> simp
    rw [Ray.tilt,he,FixedCenter.Large.Plane.tablePartition_zero,Complex.ofReal_re,
      div_self (PhaseDiagram.XY.partition_pos _ _ _).ne']
  rw [hz,one_mul]
  rfl

theorem density_eq (k : ℕ) (t : ℝ) :
    density (size k) t = cubeGain betaChi (N := 2) 0 1 0 t k := by
  rw [cubeGain,cube_eq k t,mul_div_cancel_right₀ _
    (Susceptibility.Cycle.cube_pos betaChi_pos.le Ray.axes 0 0 k).ne',zero_field]
  rfl

theorem density_tendsto (t : ℝ) :
    Tendsto (fun k => density (size k) t) atTop (𝓝 (pressure t)) :=
  (Susceptibility.Cycle.tendsto betaChi_pos.le Ray.axes 0 t).congr fun k => (density_eq k t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
