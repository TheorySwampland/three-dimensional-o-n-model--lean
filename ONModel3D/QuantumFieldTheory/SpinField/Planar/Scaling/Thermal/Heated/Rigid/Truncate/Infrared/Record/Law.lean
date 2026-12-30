module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Leg

/-! An angular insertion against the ground state annihilates the entire two-leg reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Dose.Neutral.Dipole (vacuum vacuum_unit vacuum_orthogonal base)
open Dose.Neutral.Fourier (sign charge two)
open Dose.Leg.Insert (neutral)
open Infrared.Channel (ground)
open Infrared.Wedge (DipoleLaw Inserts)

variable (r : Bond.Radial Q Δ μ) (hd : RadialData r e) {x : Magnetic r.K Δ}
    (hx : Eigen (magneticExtension r.K) Δ (95/32) x)
    (hn : x ∈ neutral r.K Δ) (hi : Intrinsic x)
include hd hx hn hi

theorem Intrinsic.dipole : DipoleLaw r.K Δ (95/32) x := by
  intro v w hv
  have hq : charge ![true,false] = 0 := by simp [charge,sign,Fin.sum_univ_two]
  have hp := hi.pair hd.geometry (vacuum_unit r hd.geometry) hd.pair
    (by norm_num : (1:ℝ) ≤ 95/32) (by norm_num) hx
    (vacuum_orthogonal r hd.geometry hx (by norm_num)) hv hq
  rw [two hq,Fin.sum_univ_two,inner_add_right,
    ← Infrared.Wedge.Kernel.two_color r hd.orthogonal hd.geometry hn hv] at hp
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hp
  linarith only [hp]

theorem Intrinsic.zero (ht : Inserts (95/32) e x (ground hd.geometry e)) :
    ⟪x,base r.K Δ⟫_ℝ = 0 := by
  by_contra h
  have he := Infrared.Wedge.same r hd.geometry hd.words hd.odd (hd.finite _)
    (by norm_num : (0:ℝ)<95/32) hd.energy_pos hn (Infrared.Wedge.Ground.neutral hd.geometry e)
    hx hd.eigen (hi.dipole r hd hx hn) hd.dipole h hd.positive.ne' ht
  linarith only [he,hd.upper.trans_le (min_le_right ..)]

theorem Intrinsic.two_zero (ht : Inserts (95/32) e x (ground hd.geometry e))
    {v w : Point 2} (hv : Good (![v,w] : Config 2 2)) :
    ⟪x,state (magneticExtension r.K) Δ ![0,0] ![v,w]⟫_ℝ +
    ⟪x,state (magneticExtension r.K) Δ ![1,1] ![v,w]⟫_ℝ = 0 := by
  rw [← Infrared.Wedge.Kernel.two_color r hd.orthogonal hd.geometry hn hv,
    hi.dipole r hd hx hn hv,hi.zero r hd hx hn ht,mul_zero,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
