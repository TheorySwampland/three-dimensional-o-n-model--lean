module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Gram

/-! The squared norm of the centered color trace is exactly the
connected singlet reading, with the radius squared to account
for reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)

def shell (K : Kernel 2) (Δ : ℝ) (ht : 0 < t) (ht' : t < 1) : Magnetic K Δ :=
  ((2*t)^(2*Δ) / 2) • ∑ i : Fin 2, vector (magneticExtension K) Δ (doublet ht ht' i)

def centered (K : Kernel 2) (Δ : ℝ) (ht : 0 < t) (ht' : t < 1) : Magnetic K Δ :=
  shell K Δ ht ht' - vacuum K Δ

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
include h

theorem unit_pair (ht : 0 < t) (ht' : t < 1) :
    ⟪vacuum r.K Δ,shell r.K Δ ht ht'⟫_ℝ = 1 := by
  rw [shell,real_inner_smul_right,Fin.sum_univ_two,inner_add_right,
    vacuum_doublet r h,vacuum_doublet r h,Real.rpow_neg (by positivity)]
  have hp := Real.rpow_pos_of_pos (show 0 < 2*t by positivity) (2*Δ)
  field_simp
  ring

theorem square (ht : 0 < t) (ht' : t < 1) :
    ‖shell r.K Δ ht ht'‖^2 = Bond.Singlet.read r.K Δ (t^2) + 1 := by
  rw [← real_inner_self_eq_norm_sq,shell,real_inner_smul_left,real_inner_smul_right,sum_inner]
  simp only [inner_sum,gram r h]
  have hp : (4 * t^2)^(2*Δ) = (2*t)^(2*Δ) * (2*t)^(2*Δ) := by
    rw [show 4 * t^2 = 2*t * (2*t) by ring,Real.mul_rpow (by positivity) (by positivity)]
  rw [trace _ _ (sq_pos_of_pos ht),hp]
  ring

theorem norm_sq (ht : 0 < t) (ht' : t < 1) :
    ‖centered r.K Δ ht ht'‖^2 = Bond.Singlet.read r.K Δ (t^2) := by
  rw [centered,norm_sub_sq_real,square r h,real_inner_comm,unit_pair r h,
    ← real_inner_self_eq_norm_sq (vacuum r.K Δ),vacuum_unit r h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
