module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Minus

/-! The first descendant and both ground state matrix elements on the chosen endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Thermal.Infrared
open Reheat (componentKernel)
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open Stress.Fusion.Odd (Full)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Kernel 2} {Δ e η c C : ℝ} {μ : Crossing.Spectrum}

open Dose.Leg (axial sector)
open Dose.Leg.Insert (prepare)
open Dose.Neutral.Dipole (base)
open Channel (ground)

namespace RadialData

variable {r : Bond.Radial Q Δ μ} (h : RadialData r e)

include h in
theorem energy_pos : 0 < e := by
  linarith only [h.lower,r.lower]

theorem eigen : Eigen (magneticExtension r.K) Δ e (ground h.geometry e) :=
  Channel.ground_eigen h.geometry h.energy_pos h.edge

theorem dipole : Wedge.DipoleLaw r.K Δ e (ground h.geometry e) := by
  have he : 1 ≤ e := by linarith only [h.lower,r.lower]
  have he' : e < 3 := by linarith only [h.upper.trans_le (min_le_right ..)]
  intro v w hv
  exact Wedge.pair_law r h.geometry h.orthogonal h.pair h.edge he
    (lt_add_one _) he' h.eigen (Wedge.Ground.neutral h.geometry e) hv

include h in
theorem descendant (i : Fin 3) : ∃ v ∈ axial r.K Δ i, Eigen (magneticExtension r.K) Δ (Δ+1) v ∧
    ⟪v,v⟫_ℝ = 1 ∧ axial r.K Δ i ≤ sector (Δ+1) v :=
  h.geometry.descendant (h.finite _) (by linarith only [r.lower]) (by linarith only [r.upper]) h.odd i

theorem amplitude (i : Fin 3) {v : Point 2} (hv : v ≠ 0) (hv' : radius v < 1/4) :
    ⟪prepare r.K Δ e i (ground h.geometry e),Dose.Leg.pole r.K Δ v⟫_ℝ =
      ⟪ground h.geometry e,base r.K Δ⟫_ℝ * radius (axis i - (1/2:ℝ) • v)^(e-2*Δ) :=
  Wedge.amplitude r h.geometry h.words h.dipole i hv hv'

end RadialData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
