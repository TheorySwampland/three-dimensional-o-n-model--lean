module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Abstract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! The angular continuation and the trace actions on the same physical
grid give the preparation theorem on the upper half plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Modular.Inclusion (Kinematics)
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

theorem physical_half (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {c Δ A : ℝ} {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {hc : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (hA : 1 ≤ A) (hX : DensityReads hc (future.indicator F) X)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure) :
    Prepares ((P₀).net.cut 0) (P₀).vacuum (j₀ (fieldSource hx)) (prepareCost Δ * A^4) := by
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have hj : j₀ (Planar.Recovery.Plane.vacuum Q) = (P₀).vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he
  have hΩ : ‖(P₀).vacuum‖ ≤ 1 := by rw [← hj,LinearIsometry.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have hact : Fan.Acts ((P₀).net.cut 0) j₀ hm.1 c := by
    intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K hY hs
  exact DensityReads.prepares_half hν hS hp hQ hn hΔ hr hΩ hj
    (angleReach r hν hS ha hl hn hu hv ht he hp hQ) hact h hA hX hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
