module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Identity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction of the disk generator to two first moments on the
same bounded ball. Each functional comes from the stated physical
background, with norm bounded by its uniform-source majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology Real
open Critical.Interaction NonGaussian
open Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization mirror_preserving future)
open Planar.Recovery.Plane.Embedding (j)
open Sphere (calibrate)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open MirrorCap.Shift (dimension)
open Radial (Regular)

structure Moment {Q : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (A : ℝ) (F : Point 2 → ℝ) where
  X : Lp ℝ 2 Q.toMeasure
  φ : Mean.Functional
  bulk : Density.Bulk hu F X
  law : Mean.Law hu X φ
  bound : ‖φ‖ ≤ Band.pressure hu A

abbrev Reading {Q : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (A T : ℝ) (f : ℝ → ℝ) := Moment hu A (radial (3-Δ) T f)

def flux {Q : FieldLaw 2} {c Δ A T : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ} {f : ℝ → ℝ}
    (v : Reading hu A T f) := 2*π * Mean.eval v.φ (inside (3-Δ) T f)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {x : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ A T : ℝ} {f : ℝ → ℝ}
    (r : Realization ρ ν.toMeasure Q x X (fun n => Planar.Recovery.Strong.Mesh.field S
      (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hw : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hw ht he
local notation "J" => j r hν hS ha hl hn hu (nested_le U hw) ht he
local notation "u₀" => And.left (And.right (calibrate hν hS hp hQ hd))

include hn hc in
theorem reading (hA : 0 < A) (hT : 0 < T) (hf : Regular f)
    (hF : Upper (3-Δ) A (radial (3-Δ) T f)) :
    ∃ v : Reading u₀ A T f, Generator.Heat hν hS ha hl (vector u₀ (radial (3-Δ) T f))
      (Mean.eval v.φ (Radial.density (3-Δ) T f)) := by
  have hz := mirror_preserving hν hS hl
  have hΔ := prepare_dimension hν hS hp hQ hd
  have hr := (calibrate hν hS hp hQ hd).2.2
  have hcov := (Rigid.Special.Interior.system hν hS hp hQ hd hc).normalized
  obtain ⟨Y,hY⟩ := hF.reads u₀ (dimension hΔ)
  obtain ⟨φ,hφ,hb⟩ := Mean.exists_of_upper hν hS hp hQ hd hc hz hA.le hF hY
  have he' := Density.double hz (dimension hΔ) hF (fun x => by
    rw [← Radial.raw_eq,← Radial.raw_eq,Sphere.reflection_radius]) hY
  exact ⟨⟨_,φ,he',hφ,hb⟩,Radial.value hν hS ha hl hn hΔ hr hcov hA hT hf hF hY hφ⟩

include hc in
theorem physical (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G) (hC : Corner.Circles G)
    (hA : 1 ≤ A) (hT : 0 < T) (hf : Regular f)
    (hF : Upper (3-Δ) A (radial (3-Δ) T f))
    (hF' : Upper (3-Δ) A (radial (3-Δ) T (reverse f))) :
    ∃ (v : Reading u₀ A T f) (w : Reading u₀ A T (reverse f)),
      skew u₀ G J T f = flux v - flux w := by
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨v,hv⟩ := reading hν hS ha hl hn hp hQ hd hc hA' hT hf hF
  obtain ⟨w,hw'⟩ := reading hν hS ha hl hn hp hQ hd hc hA' hT hf.reverse hF'
  have hΔ := prepare_dimension hν hS hp hQ hd
  have hcov := (Rigid.Special.Interior.system hν hS hp hQ hd hc).normalized
  refine ⟨v,w,?_⟩
  rw [Generator.physical r hν hS ha hl hn hu hw ht he hp hQ hd hc K hD hY hA hF hF' hC hv hw',
    identity hcov hΔ hT hf hF hF' v.bulk w.bulk v.law w.law,mul_sub,flux,flux]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split
end
