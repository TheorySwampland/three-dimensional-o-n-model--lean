module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-! A radial vector orthogonal to a low band gives a bounded,
completely monotone sequence after rescaling each dyadic moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Filter MeasureTheory
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (step variation total Regular weight weight_pos weight_pow)
open scoped Topology
open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Insertion
open Stress.Insertion.Radial hiding step
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a : ℝ} {x y : Space G Δ}

def tick (k : ℕ) := ((2:ℝ)^k)⁻¹

theorem tick_unit (k : ℕ) : UnitRadius (tick k) :=
  ⟨by unfold tick; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩

theorem tick_weight (a : ℝ) (k : ℕ) : (tick k)^a = Moment.weight a k := by
  rw [tick,Moment.weight,Real.inv_rpow (by positivity : (0:ℝ) ≤ 2^k),Real.rpow_neg (by positivity)]

theorem tick_add (j k : ℕ) : tick (j+k) = tick j * tick k := by
  rw [tick,tick,tick,pow_add,mul_inv]

theorem weight_add (a : ℝ) (j k : ℕ) : Moment.weight a (j+k) = Moment.weight a j * Moment.weight a k := by
  rw [weight_pow,weight_pow,weight_pow,pow_add]

def sample (a : ℝ) (x y : Space G Δ) (k : ℕ) :=
  ⟪x,flow G Δ (tick k) y⟫_ℝ / Moment.weight a k

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem hankel (a : ℝ) (x : Space G Δ) : HankelPositive (sample a x x) := by
  intro ι _ d c n
  let z (i : ι) := (c i / Moment.weight a (d i)) • flow G Δ (tick (d i)) x
  have hz := div_nonneg (flow_nonneg hc hb (tick_unit n) (∑ i, z i)) (Moment.weight_pos a n).le
  refine hz.trans_eq ?_
  rw [map_sum,sum_inner,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [z,map_smul,real_inner_smul_left,real_inner_smul_right,
    flow_mul hc hb (tick_unit n) (tick_unit _),flow_inner hc hb (tick_unit _)
      ((tick_unit n).mul (tick_unit _)),sample,weight_add,tick_add]
  rw [mul_left_comm (tick (d i)),← mul_assoc]
  ring

theorem diagonal (ha : 0 ≤ a) (hx : x ∈ (Radial.Band G Δ a)ᗮ) (k j : ℕ) :
    0 ≤ step (sample a x x) j k := by
  apply (hankel hc hb a x).completeMonotone _ k j
  refine ⟨‖x‖^2,fun n => ?_⟩
  have hu := Stress.Multiple.Expansion.orthogonal_decay hc hb ha (tick_unit n) hx
  rw [tick_weight] at hu
  rw [sample,abs_div,abs_of_pos (Moment.weight_pos _ _),div_le_iff₀ (Moment.weight_pos _ _)]
  exact ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
