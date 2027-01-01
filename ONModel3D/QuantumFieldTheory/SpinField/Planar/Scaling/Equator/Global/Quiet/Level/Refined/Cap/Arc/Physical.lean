module
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Supply
import Mathlib.Tactic.Positivity

/-! Physical action on the rays and uniform exterior preparation for every compact test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory NonGaussian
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

open Planar.Recovery.Plane (space past halfSpace recordSpace)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric Set
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)

theorem physical {Δ : ℝ} (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀) (hC : Corner.Circles P₀)
    (d : Scalar.Law Q (Real.sqrt (Rigid.line Q 1))⁻¹ Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1) :
    Supply P₀ j₀ d := by
  have href := Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp d.scales d.conformal
    K hD hY hC
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  refine ⟨⟨_,hm.1,?_⟩,fun A hA L => ?_,fun L hL A hA a ha' => ?_⟩
  · intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K hY hs
  · exact Refined.Supply.physical r hν hS ha hl hn hu hv ht he hp hQ K href.covers
      d.unit hΔ d.regular hA L
  have hx : MemLp (fun z => Real.exp (Level.reading d.unit a.f z)) 2 Q.toMeasure :=
    a.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp Real.exp)
  have heq : Fast.vector j₀ a = j₀ (fieldSource hx) := by
    rw [fieldSource,expVector_congr hx a.finite (reading_ae d.unit _)]
    rfl
  rw [heq]
  intro z δ e hb he' h₀ h₁ X hX hy
  exact Scaled.physical r hν hS ha hl hn hu hv ht he hp hQ K href.covers
    hΔ d.regular hL ha' hA hb he' (Fast.reads d a ha') hX h₀ h₁ hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
