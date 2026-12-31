module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Vacuum
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Reader
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Normalize
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Sign
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History

/-! The norm used for the scalar reading on the physical sphere is
exactly the divisor of the variable radial reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Bond (width)
open Uniqueness (Realizes)
open Dose.Leg (Geometry)
open Dose.Recovery (candidate)
open Dose.Neutral.Dipole (vacuum)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_boundary betaChi_pos)
open PhaseDiagram Filter MeasureTheory
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u s : ℕ → ℕ} {p : Ultrafilter ℕ} {ρ M : ℝ} {X : ℕ → Bond.Observable}

theorem scalar (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Compact.Input ν p u s X ρ M) (hρ : 0 < ρ) (hr : ρ < 3)
    (hs : ∀ᶠ i in p, Unit.Scalar (X i))
    (hc : ∀ᶠ i in p, ∫ σ, X i σ ∂ν.toMeasure = 0)
    (hp : ∀ᶠ i in p, Synchronous.Positive (X i))
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit
      (fun i => Projection.normalized ν (X i) (width 1 (u i))) (Unit.epsilon g (candidate f Q)) := by
  have sc := (primary_dimension hν hS hf hQ).1
  have hm := (primary_system hν hS hf hQ).regular.products
  have hx := Unit.read_at hν hS hf hQ h hk hρ hr ha hs hc
    (hp.mono fun _ hi B hB => by
      rw [show ν = XY.freeState betaChi from free_unique hν free_boundary]
      exact Small.pair_nonpos betaChi_pos.le hi hB) g sc unit
  rw [show unit.val = 1 from rfl,Real.one_rpow,one_smul] at hx
  intro w
  refine (Compact.test hν hS hf h hk hm ha le_rfl hx (Read.atom w)).congr fun i => ?_
  dsimp only
  rw [Read.Word.Variable.response_eq,Projection.normalized,Projection.D_eq_DX hν]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem subtract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    {x : Read.space Q (dimension f Q)}
    (hx : Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit X x) (c : ℝ) :
    Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit (fun i => X i - c • 1)
      (x - c • vacuum (normalizedKernel Q) (dimension f Q)) :=
  hx.sub ((Atomic.vacuum hν hS hf hQ h hk (primary_dimension hν hS hf hQ).1).smul c)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
