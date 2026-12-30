module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Target
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Windows
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! The transverse stress response is a divergence spectrum on the
physical network, with the real windows of that same network. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves)
open Pair.Physical (value)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Vacuum (network)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)
local notation "τ" => Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν (nested_le U hV) (ht.mono_left hu)
local notation "R" => plane hν hV (ht.mono_left hu)

variable {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {A η d B : ℝ}

local notation "𝒢" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hV ht he

variable {C γ c H b α κ : ℝ}

include r in
/-- Each transverse component of the response has a physical divergence spectrum. -/
theorem flux_transfer (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 1 < A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hR : ∀ j, ContinuousOn (value W Y k hk A j) (clusterLaws ν S p)) (hM : Moves hν W Y k α κ A)
    (hK : Kinematics 𝒢) (hD : DiskLaw 𝒢) (hY : Rays 𝒢) (i : Fin 2) :
    Nonempty (Transfer.Divergence (value W Y k hk A (Equiv.swap 0 2 (Equiv.swap 1 2 i.succ))) p Q
      (fun _ => network 𝒢)) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA.le
  have hC := time_clock hν hV (ht.mono_left hu)
  have hS' := shifts hν hV (ht.mono_left hu)
  have hw := flux_form r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA hq hU hr hR hM
  have hs := flux_spherical r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ
  obtain ⟨σ,hσ,J,hJ⟩ := Radial.exists_spectrum hw hC hS' hs
  obtain ⟨D,_,hd⟩ := flux_decay r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA₀ hq hU hr hR
  obtain ⟨hf,_,⟨C₁,h₁⟩,hcol⟩ := Radial.spectrum_caps (hd 0) hσ
  obtain ⟨C₂,h₂⟩ := hcol i
  have hnet := flux_network r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hA₀ hw hσ J hJ
    (by norm_num : (0:ℝ) < 6) h₁
  let g := Trace.actual_grid hν hS ha hl hn hu hV ht he
  obtain ⟨V',hv,hrot⟩ := Margin.rotations hK g.rail
  have hwin := windows hK hD g.propagates hY hv hrot hnet hσ Radial.kernel_radial
    (by norm_num : (0:ℝ) < 6) h₁ i (by norm_num : (0:ℝ) < 8) h₂
  refine ⟨⟨_,_,⟨C₂,h₂⟩,?_,hwin⟩⟩
  intro v
  exact (flux_value r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA₀ hq hU hr i.succ v).trans
    (hw.column_target hC hS' hσ J hJ i v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
