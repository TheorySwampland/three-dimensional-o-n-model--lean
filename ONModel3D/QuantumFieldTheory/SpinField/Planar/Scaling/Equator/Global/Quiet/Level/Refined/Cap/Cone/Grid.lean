module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Physics
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Compose

/-! Choose the magnetic rotations before the physical heat construction so all actions use exactly the prescribed net, clock and embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open UniqueCFT.Entropy.Pulse (planeNet)
open Thermal.Dose.Transport.Physical (physical_stage physical_geometric physical_heated_of_fades disc_disk)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ c : ℝ}
    (r : Realization ρ ν.toMeasure Q π X
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "T₀" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)
local notation "M₀" => Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu)
local notation "S₀" => Surface r hν hS ha hl hn hu hv ht he
variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : Conformal (Magnetic.kernel Q) Δ) (d : Scalar.Law Q c Δ)

include hp hQ hc d in
theorem grid (K : Kinematics G₀) (hD : DiskLaw G₀) (hY : Rays G₀) :
    ∃ f : S₀, ∀ (θ : ℝ) (y : space Q),
      f.rotations θ (J₀ y) = J₀ ((turn_keeps hν hS hp hQ θ).act y) := by
  obtain ⟨W,hW,hj⟩ := Stabilizer.Spatial.implement r hν hS ha hl hn hu hv ht he hp hQ K
  obtain ⟨b,hb⟩ := Dilation.physical_dilates hν hS ha hl hn hu hv ht he K hD hY
  have hs := physical_stage r hν hS ha hl hn hu hv ht he K hW b
  have hg := physical_geometric r hν hS ha hl hn hu hv ht he K hW b
    (Disk.physical_composes r hν hS ha hl hn hu hv ht he hp d.scales hc K hD hY hW b)
  obtain ⟨m,q,hm⟩ := physical_heated_of_fades r hν hS ha hl hn hu hv ht he K hW b hg
    (Purity.Fade.fades hν hv (ht.mono_left hu))
  exact ⟨⟨K,hD,hY,W,hW,b,hb,hs,hg,m,q,hm⟩,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
