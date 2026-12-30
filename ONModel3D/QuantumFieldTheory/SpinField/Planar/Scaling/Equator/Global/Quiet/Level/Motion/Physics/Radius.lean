module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Density.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! The modular conjugation of a centred disk composed with time
reversal is the Kelvin action at the same radius on every magnetic
vector of the lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space vacuum common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ} {s : ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)
local notation "Θ" => Dilation.Reality.plane hν (nested_le U hv) (ht.mono_left hu)
local notation "h₀" => common hν hS ha hl hn

include hp in
theorem physical_radius (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (hs : 0 < s) (x : space Q) :
    (mirror (double_standard G hs)).act ((Θ).act (J x)) =
      J (Path.atRadius hd hc h₀ hs x) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨M,W,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  obtain ⟨D,I,-,hL,hT,-,P,hP⟩ := MagneticNet.on_grid r hν hS ha hl hu hv ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  have hi := MagneticNet.magnetic_surjective r hν hS ha hl hn hu (nested_le U hv) ht he
    hp hQ hM P hr had hw I hP
  let hreg := FirstZero.cluster_regular hν hS hp hQ
  have hR : Path.Reads hreg hr had hw I := by
    intro m l u y hy
    obtain ⟨χ,hχ,hx⟩ := ordered_projection r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hM
      hr had hw P I hP l u
    rw [hy.unique hr had hw hM.2.2.2.1 (k' := UniqueCFT.GNS.Spectrum.Wick.wordLaplace u) (v' := joint hr had hw l χ) ⟨χ,rfl,hχ⟩
      (fun _ _ => rfl)]
    exact hx
  refine Path.on_plane hreg hd hc h₀ hr had hw hM.2.2.2.1 hs hR hi
    (Path.real_words r hν hS ha hl hn hu (nested_le U hv) ht he hreg) (fun {v w} h => ?_) x
  exact physical_mirrors hν hS hp hQ hd ha hl hn hu hv ht he K hD hY hM D hA hw hL hT hs h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
