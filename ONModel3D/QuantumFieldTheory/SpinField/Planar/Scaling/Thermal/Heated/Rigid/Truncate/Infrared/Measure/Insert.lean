module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Positive

/-! Angular positivity of the dipole source gives the insertion equations at the ground vector. -/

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


open Uniqueness.Rank.Radial.Angular
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass_nonneg)
open NonGaussian.Bridge.Arm (readCharge)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Copy (center_eq sign_test)
open Dose.Neutral.Dipole (vacuum emptyWord)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {n : ℕ} {l : ℕ → Observable → ℝ} {x : Magnetic r.K Δ}
    {a b : ℕ → Site} {N : ℕ → ℝ}

open Dose.Leg.Insert (neutral)
open Dose.Neutral.Dipole (vacuum_orthogonal)
open Infrared.Channel (ground)

include hd

include m in
theorem angular_profile : Profile r.K Δ := by
  have hg := hd.geometry
  rw [hd.kernel] at hg ⊢
  exact Infrared.Moving.Kernel.profile m.realized m.raw m.hs hg r.lower

theorem insert_limit (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : AtCentre m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    (hx : m.Limit r (fun i => response (m.law i) (a i) (b i) (N i)) x)
    (he : Eigen (magneticExtension r.K) Δ (95/32) x) :
    x ∈ neutral r.K Δ ∧ Infrared.Wedge.Inserts (95/32) e x (ground hd.geometry e) := by
  have hn := m.neutral_limit r hd hl hx
  have hs := m.source r hd hp hl hN hx
  have hq : (95:ℝ)/32 ≠ e := by linarith only [hd.upper.trans_le (min_le_right ..)]
  have p := m.angular_profile r hd
  have hc (t : ℝ) (ht : 0 < t) (ht' : t < 1/4) :
      p.Positive r.upper t x (ground p.geometry e) :=
    p.of_pair r.upper hd.energy_pos hd.edge (fun k => hs.label_zero p r.upper ht ht' k)
  exact ⟨hn,Infrared.Moving.Column.inserts r hd.orthogonal p hd.words r.upper hn
    (Infrared.Wedge.Ground.neutral hd.geometry e)
    (vacuum_orthogonal r hd.geometry he (by norm_num)) hd.eigen
    (Infrared.Wedge.orthogonal hd.geometry he hd.eigen hq) (flip_ground hd.geometry 0 e)
    hc (95/32)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
