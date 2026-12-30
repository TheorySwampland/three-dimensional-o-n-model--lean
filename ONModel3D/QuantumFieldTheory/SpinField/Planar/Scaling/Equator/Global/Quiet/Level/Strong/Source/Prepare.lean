module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
import Mathlib.Tactic.Linarith

/-! The comparison field on a disk can be prepared from the disk
exterior at a cost controlled by its local strength. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future past halfSpace recordSpace)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem cap_prepare (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀)
    {c Δ T R : ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {hc : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {hd : Scales Q Δ} {hs : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    (hcov : Disk.Covers hd hs hm P₀ j₀) (hconf : Conformal (Magnetic.kernel Q) Δ)
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hR : 0 < R) (hT : 0 < T) (hA : 1 ≤ T * R^(3-Δ))
    (hX : DensityReads hc (future.indicator (capField Δ T R)) X)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure) :
    Prepares (planeNet (P₀).net (Metric.ball 0 R)) (P₀).vacuum (j₀ (fieldSource hx))
      (diskCost Δ 1 * (5000 * (T * R^(3-Δ)))^4) := by
  have hs' := inv_pos.mpr hR
  have hg := capField_scaled hΔ hT.le hR
  have hA' : 1 ≤ 5000 * (T * R^(3-Δ)) := by linarith only [hA]
  have hy := dilated_reads hs' hd ⟨hΔ.1,by linarith only [hΔ.2]⟩ hT.le
    (capField_upper hT.le Δ R) hX
  have hy' := hy.exp_mem hΔ hr hg (zero_lt_one.trans_le hA')
  obtain ⟨u,hΩ,hj,hu'⟩ :=
    Disk.physical_dilation r hν hS ha hl hn hu hv ht he hp hd hconf K hD hY hs'
  have hcap := hu' R hR
  rw [inv_mul_cancel₀ hR.ne'] at hcap
  have heq : u (j₀ (fieldSource hx)) = j₀ (fieldSource hy') := by
    rw [hj,scale_fieldSource hs' hd hx hy']
  exact Prepares.transport u hΩ hcap heq
    (physical_disk r hν hS ha hl hn hu hv ht he hp hQ K hcov hΔ hr
      hg hA' hy hy' zero_lt_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
