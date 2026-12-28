module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.State

/-! Orthogonal channel readings have the required signs in the charge
patterns. The singlet reading subtracts one unit of vacuum exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

def four (K : Kernel 2) (Δ : ℝ) (ξ : ℂ) (l : Fin 4 → Fin 2) :=
  (4*‖ξ‖)^(2*Δ) * K 4 l (point ∘ frame ξ)

theorem pattern_color (K : Kernel 2) (Δ : ℝ) (ξ : ℂ) (s : Fin 4 → ℝ) :
    Crossing.pattern (K 4) Δ s ξ = color s (four K Δ ξ) := by
  unfold Crossing.pattern color
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def response (K : Kernel 2) (Δ t s : ℝ) (z : ℂ) (l : Label) :=
  ⟪vector K Δ t unitAxis l,flow (magneticExtension K) Δ s (vector K Δ t (point z) l)⟫_ℝ

variable (h : Dose.Leg.Geometry K Δ) (ht : 0 < t) (ht' : t < 1)
    (hz : ‖z‖ = 1) (hs : UnitRadius s) {ξ : ℂ} (hξ : ((t^2*s:ℝ):ℂ)*z = ξ)
include h ht ht' hz hs hξ

theorem entry (i j u v : Fin 2) :
    ⟪leg K Δ t unitAxis i j,flow (magneticExtension K) Δ s (leg K Δ t (point z) u v)⟫_ℝ =
      four K Δ ξ ![v,u,i,j] := by
  have he : ‖ξ‖ = t^2*s := by
    rw [← hξ,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hs.1.le)]
  rw [four,he,heat h ht ht' hz i j u v hs,hξ]
  rfl

theorem readings (hv : Pair.UnitVacuum K Δ) :
    response K Δ t s z .singlet = trace (four K Δ ξ) - 1 ∧
    response K Δ t s z .odd = skew (four K Δ ξ) ∧
    response K Δ t s z .diagonal = diagonal (four K Δ ξ) ∧
    response K Δ t s z .shear = shear (four K Δ ξ) := by
  have he := entry h ht ht' hz hs hξ
  have hu (i : Fin 2) : ⟪leg K Δ t unitAxis i i,vacuum K Δ⟫_ℝ = 1 := by
    rw [real_inner_comm,leg_inner h ht ht' axis_unit,ite_eq_left rfl]
  have hy (i : Fin 2) : ⟪vacuum K Δ,flow (magneticExtension K) Δ s
      (leg K Δ t (point z) i i)⟫_ℝ = 1 := by
    rw [← flow_symm h.conformal h.bounded hs,Dose.Neutral.Dipole.flow_vacuum h hs,
      leg_inner h ht ht' (point_unit hz),ite_eq_left rfl]
  unfold Pair.UnitVacuum at hv
  simp only [response,vector,map_add,map_sub,map_smul,Dose.Neutral.Dipole.flow_vacuum h hs,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,he,hu,hy,hv,trace,skew,diagonal,shear]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
