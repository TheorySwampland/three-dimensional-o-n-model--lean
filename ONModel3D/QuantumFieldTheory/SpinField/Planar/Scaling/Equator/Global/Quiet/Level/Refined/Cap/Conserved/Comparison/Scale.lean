module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Packet
import Mathlib.Tactic.Ring

/-! Keep the existing dimension-three window and explicitly track its
coefficient on a mode of energy d. The residual still costs p minus three. -/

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

open Stress.Multiple.Expansion (orthogonal_decay)
open Stress.Insertion.Radial (UnitRadius)

def scale (d : ℝ) (r : Spacing) := r.val^(d-3)

theorem scale_pos (d : ℝ) (r : Spacing) : 0 < scale d r :=
  Real.rpow_pos_of_pos r.property _

theorem Packet.radial (ha : Packet A G₀ Δ p d v) (hl : MagneticLaw μ K Δ)
    (hp : 0 ≤ p) (hr : r.val ≤ 1) :
    ‖Table.vector G₀ Δ (A.approx Δ r 0) - scale d r • v‖ ≤
      r.val^(p-3) * ‖Table.vector G₀ Δ A - v‖ := by
  have hu : UnitRadius r.val := ⟨r.property,hr⟩
  have he : scale d r • v = r.val^(-3:ℝ) • flow G₀ Δ r.val v := by
    rw [ha.mode _ hu,smul_smul,← Real.rpow_add r.property,
      show (-3:ℝ)+d = d-3 by ring]
    rfl
  rw [Table.vector_approx hl.conformal hl.orbit ha.valid hr,he,← smul_sub,← map_sub,
    norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg r.property.le _),
    show p-3 = -3+p by ring,Real.rpow_add r.property,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (orthogonal_decay hl.conformal hl.orbit hp hu ha.band)
    (Real.rpow_nonneg r.property.le _)

theorem Packet.center (ha : Packet A G₀ Δ p d v) (hl : MagneticLaw μ K Δ)
    (hp : 0 ≤ p) (hr : r.val ≤ 1/32) (x : Point 2) :
    ‖Table.vector G₀ Δ ((A.approx Δ r x).center Δ enlarge x) -
      enlarge.val^(3:ℝ) • (scale d (width enlarge r) • v)‖ ≤
    r.val^(p-3) * (enlarge.val^p * ‖Table.vector G₀ Δ A - v‖) := by
  rw [Table.center_approx,Table.vector_mul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg enlarge.property.le _)]
  refine (mul_le_mul_of_nonneg_left (ha.radial hl hp (r := width enlarge r) (enlarge_le hr))
    (Real.rpow_nonneg enlarge.property.le _)).trans_eq ?_
  change enlarge.val^(3:ℝ) * ((enlarge.val*r.val)^(p-3) * _) = _
  rw [Real.mul_rpow enlarge.property.le r.property.le,← mul_assoc,← mul_assoc,
    ← Real.rpow_add enlarge.property,show 3+(p-3) = p by ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
