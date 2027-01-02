module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Physical

/-! Recover the physical witnesses for a calibrated law on its actual grid, including the two distinct reflection identities. -/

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

include hp hQ hc in
theorem witness (K : Kinematics G₀) (hD : DiskLaw G₀) (hY : Rays G₀)
    (q : Lower.Source G₀ t (nested U V)) (hd : Cell.Dilates G₀) (hs : Rim.Small G₀)
    (hf : ExteriorFinite (G₀).vacuum (planeNet (G₀).net)) :
    Nonempty (Physics G₀ J₀ d) := by
  obtain ⟨f,hj⟩ := grid r hν hS ha hl hn hu hv ht he hp hQ hc d K hD hY
  have hg := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hN (A : Set ℂ) (ho : IsOpen A) : M₀ A = planeNet (G₀).net A := (hg.plane ho).symm
  refine ⟨⟨T₀,f.rotations,f.space,f.speed,f.dilates,f.kinematics,M₀,_,_,_,f.projection,
    f.stage,f.heated,f.reading r hν hS ha hl hn hu hv ht he,hN,
    disc_disk hν hS ha hl hn hu hv ht he,Timelike.positioned f hp d hc,
    Disk.translated r hν hS ha hl hn hu hv ht he d.conformal,
    fun {_} hr => Disk.physical_scaling r hν hS ha hl hn hu hv ht he hp d.scales hc
      f.kinematics f.disks f.rays f.space f.speed hr,?_,?_,
    Stabilizer.Spatial.Time.physical r hν hS ha hl hn hu hv ht he hp K hD hY d,
    Stabilizer.Reality.physical r hν hS ha hl hn hu hv ht he,
    t,nested U V,q,hd,hs,hf⟩⟩
  · intro _ _ _ _ _ _ m _ P θ y hy
    exact Stabilizer.Spatial.rotate hν hS hp hQ f.space hj m P θ hy
  intro _ _ g h r hr a ha
  exact Filtered.wave f hp d hc g h ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
