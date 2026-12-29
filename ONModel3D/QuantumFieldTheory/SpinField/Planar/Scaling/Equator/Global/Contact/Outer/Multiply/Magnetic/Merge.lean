module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Division

/-! A geometric cut between buffered patches can be recombined while
preserving the compression identity against the same exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Contact (sampledInformation)
open Rows (varying)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

open Rows (Tracks referenceTable)

variable {F G P Q J L K : Set ℂ} {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

include hS ha hl hn he in
set_option maxHeartbeats 1400000 in
theorem merge (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0)
    (hm : Cover locals E M)
    (hF : Sweep.Window F) (hG : Sweep.Window G) (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hp : IsOpen P) (hq : IsOpen Q) (hf : closure F ⊆ P) (hg : closure G ⊆ Q)
    (hd : Disjoint P Q) (hPD : P ∪ Q ⊆ D) (hpj : P ⊆ J) (hql : Q ⊆ L)
    (hcut : Grid.Division realize t K J L) (hY : Supported V t K Y) (hY' : Away V t D Y)
    (htP : Tracks ρ ν μ π g (sites t alignedPose P))
    (htQ : Tracks ρ ν μ π g (sites t alignedPose Q))
    (htF : Tracks ρ ν μ π g (sites t alignedPose (P \ F)))
    (htG : Tracks ρ ν μ π g (sites t alignedPose (Q \ G)))
    (htD : Tracks ρ ν μ π g (sites t alignedPose (D \ (F ∪ G))))
    (hx : Active realize M ν t Y F P) (hz : Active realize M ν t Y G Q) :
    Active realize M ν t Y (F ∪ G) D := by
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have h₁ := Rows.screened r hν hS ha hl hn ht he alignedPose_cell hF hP hp hf htP
  have h₂ := Rows.screened r hν hS ha hl hn ht he alignedPose_cell hG hQ hq hg htQ
  rw [aligned_diff hP hF] at htF
  rw [aligned_diff hQ hG] at htG
  rw [aligned_diff hD (hF.union hG),aligned_union hF hG] at htD
  have hR : ∀ i, sites t alignedPose P i ∪ sites t alignedPose Q i ⊆ sites t alignedPose D i := by
    have h := sites_mono hD hPD t alignedPose
    rwa [aligned_union hP hQ] at h
  have hdis := sites_disjoint hP hQ hd t alignedPose
  unfold Active
  rw [aligned_union hF hG]
  filter_upwards [hx,hz,h₁,h₂,htF.digits r,htG.digits r,htD.digits r] with
    k hx' hz' h₁' h₂' hp' hq' hr'
  obtain ⟨hf',hlf⟩ := hx'
  obtain ⟨hg',hlg⟩ := hz'
  have hsu := (Supported.of_sites hv hP (Rows.low_mem hv (referenceTable ν hf' k))).mono hpj
  have hsv := (Supported.of_sites hv hQ (Rows.low_mem hv (referenceTable ν hg' k))).mono hql
  exact ⟨_,pair_local r hν hS ha hl hn hu hv ht he hf' hg' hdis hR hi hD ho hDE hcyc hc hm
    hY' h₁' h₂' hp' hq' hr' (hcut.product hsu hsv hY hlf hlg)⟩

open Recovery.Plane.Local (rectangle)
open Loop.Time.Light.Plane (observe_mem realize_observe)

theorem single {u v : ℂ} (hP : Sweep.Window P)
    (hf : F ⊆ P) (hp : P ⊆ rectangle u v)
    (hm : locals (rectangle u v) ≤ M)
    (hY : Supported V t K Y) (hloc : Separates realize t (rectangle u v) K) :
    Active realize M ν t Y F P := by
  have hsub := sites_mono hP hf t alignedPose
  filter_upwards with k
  let T := referenceTable ν hsub k
  have hon := Rows.low_on hv T
  refine ⟨hsub,?_,hloc ((Supported.of_sites hv hP (Rows.low_mem hv T)).mono hp) hY⟩
  apply hm
  change pullback realize (Ultra.operator V T.family) ∈ _
  rw [realize_observe]
  refine observe_mem hν hv (ht.mono_left hu)
    ⟨u,v,(rectangle_eq u v).symm.subset,Eventually.of_forall ?_⟩ hon
  intro p x hx
  exact (rectangle_eq u v).subset (hp
    ((Loop.Time.Lower.Surface.fixed_test (t := t) hP p.1 p.2.1 x).mp hx))

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
