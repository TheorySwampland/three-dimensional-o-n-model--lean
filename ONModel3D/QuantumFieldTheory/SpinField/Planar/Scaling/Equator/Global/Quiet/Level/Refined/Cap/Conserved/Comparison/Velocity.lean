module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.Ring

/-! The derivative of the selected representative is taken before
the width tends to zero. Rotations preserve the exact band agreement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Insertion.Radial (angularVelocity turn velocity_deriv transverse_bound
  turn_adjoint turn_band UnitRadius)
open Stress.Multiple.Expansion.Window.Table (vector angle_deriv angle_approx)
variable {i j : Fin 3}

theorem Packet.angle (ha : Packet A G₀ Δ p d u) (hl : MagneticLaw μ K Δ)
    (hij : i ≠ j) :
    Packet (A.angle i j) G₀ Δ p d (angularVelocity G₀ Δ i j u) := by
  have hc := hl.conformal
  have ho := hl.orbit
  refine ⟨ha.valid.angle i j,ha.mode.velocity hc ho hij,?_⟩
  refine ((Band G₀ Δ p).mem_orthogonal' _).mpr fun y hy => ?_
  have hu := velocity_deriv hc ho (transverse_bound hc ho) hij ha.mode.band
  have h := ((angle_deriv hc hij ha.valid).sub hu).inner ℝ (hasDerivAt_const 0 y)
  rw [inner_zero_right,zero_add] at h
  refine h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun θ => ?_
  change ⟪turn G₀ Δ i j θ (vector G₀ Δ A) - turn G₀ Δ i j θ u,y⟫_ℝ = 0
  rw [← map_sub,turn_adjoint hc hij]
  exact ((Band G₀ Δ p).mem_orthogonal' _).mp ha.band _ (turn_band hc ho hij (-θ) hy)

theorem Packet.limit (ha : Packet A G₀ Δ p d u) (hl : MagneticLaw μ K Δ)
    (hp : 0 ≤ p) (hd : d < p) :
    Tendsto (fun r : Spacing => r.val^(3-d) • vector G₀ Δ (A.approx Δ r 0)) atBot (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : 0 < p-d := sub_pos.mpr hd
  have ht := tendsto_spacing_zero.rpow_const (p := p-d) (Or.inr he.le)
  rw [Real.zero_rpow he.ne'] at ht
  have hv := ht.mul_const ‖vector G₀ Δ A-u‖
  rw [zero_mul] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [eventually_le_atBot (⟨1,zero_lt_one⟩ : Spacing)] with r hr
  rw [Table.vector_approx hl.conformal hl.orbit ha.valid (r := r) hr,
    smul_smul,← Real.rpow_add r.property,show 3-d+ -3 = -d by ring]
  exact error hl.conformal hl.orbit ⟨r.property,hr⟩ hp ha.mode ha.band

theorem pair (ha : Packet A G₀ Δ p d u) (hb : Packet B G₀ Δ p d v)
    (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p) (hd : d < p) (hij : i ≠ j) :
    Tendsto (fun r => factor d r * ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
      ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure)
      atBot (𝓝 ⟪v,angularVelocity G₀ Δ i j u⟫_ℝ) := by
  have hi := ha.angle hl hij
  refine ((hb.limit hl hp hd).inner (hi.limit hl hp hd)).congr' ?_
  filter_upwards [eventually_le_atBot (⟨1,zero_lt_one⟩ : Spacing)] with r hr
  have hv : r.val ≤ 1 := hr
  rw [factor_eq,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Table.gram hl.moments hl.represents hl.conformal (hb.valid.origin Δ hv) (hi.valid.origin Δ hv),
    angle_approx]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun φ => mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
