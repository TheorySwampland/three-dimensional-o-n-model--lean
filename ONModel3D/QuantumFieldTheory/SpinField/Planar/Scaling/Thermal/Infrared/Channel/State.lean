module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Pair

/-! The four real two-particle vectors. The trace is centered by the
vacuum, and both components of charge two are kept. -/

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

inductive Label
  | singlet
  | odd
  | diagonal
  | shear
  deriving DecidableEq

def vector (K : Kernel 2) (Δ t : ℝ) (x : Point 2) : Label → Magnetic K Δ
  | .singlet => (1/2:ℝ) • (leg K Δ t x 0 0 + leg K Δ t x 1 1) - vacuum K Δ
  | .odd => (1/2:ℝ) • (leg K Δ t x 0 1 - leg K Δ t x 1 0)
  | .diagonal => (1/2:ℝ) • (leg K Δ t x 0 0 - leg K Δ t x 1 1)
  | .shear => (1/2:ℝ) • (leg K Δ t x 0 1 + leg K Δ t x 1 0)

theorem shot_eq (K : Kernel 2) (Δ : ℝ) (ht : 0 < t) (hx : radius x = 1) :
    shot K Δ t x = vector K Δ t x .singlet := by
  rw [shot,Dose.Neutral.Dipole.pairAt,Dose.Neutral.Dipole.traceAt,Fin.sum_univ_two,
    radius_antipodal,radius_smul ht.le,hx,mul_one,vector,leg,leg,← smul_add,smul_smul]
  rw [show (1/2:ℝ)*(2*t)^(2*Δ) = (2*t)^(2*Δ)/2 by ring]

theorem vector_mem (K : Kernel 2) (Δ : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hx : radius x = 1) (l : Label) : vector K Δ t x l ∈ Pair.space K Δ := by
  have hm := leg_mem K Δ ht ht' hx
  let U := Pair.space K Δ
  cases l with
  | singlet =>
    exact U.sub_mem (U.smul_mem (1/2:ℝ) (U.add_mem (hm 0 0) (hm 1 1)))
      (Pair.vacuum_mem K Δ)
  | odd => exact U.smul_mem (1/2:ℝ) (U.sub_mem (hm 0 1) (hm 1 0))
  | diagonal => exact U.smul_mem (1/2:ℝ) (U.sub_mem (hm 0 0) (hm 1 1))
  | shear => exact U.smul_mem (1/2:ℝ) (U.add_mem (hm 0 1) (hm 1 0))

variable (h : Dose.Leg.Geometry K Δ) (ht : 0 < t) (ht' : t < 1)

include h ht ht'

theorem vector_centered (hv : Pair.UnitVacuum K Δ) (hx : radius x = 1) (l : Label) :
    vector K Δ t x l ∈ Pair.centered K Δ := by
  refine ⟨vector_mem K Δ ht ht' hx l,?_⟩
  rw [real_inner_comm]
  rw [Pair.UnitVacuum,real_inner_self_eq_norm_sq] at hv
  cases l <;> norm_num [vector,inner_sub_right,inner_add_right,real_inner_smul_right,
    leg_inner h ht ht' hx,hv]

theorem vector_frame (l : Label) : Equivariant (fun x => vector K Δ t x l) := by
  intro Q hQ x hx
  cases l <;> simp only [vector,map_add,map_sub,map_smul,
    leg_frame h ht ht' hQ hx,Dose.Neutral.Dipole.move_vacuum h hQ]

theorem vector_flow (hu : UnitRadius s) (hx : radius x = 1) (l : Label) :
    flow (magneticExtension K) Δ s (vector K Δ t x l) = vector K Δ (s*t) x l := by
  cases l <;> simp only [vector,map_add,map_sub,map_smul,
    leg_flow h ht ht' hu hx,Dose.Neutral.Dipole.flow_vacuum h hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
