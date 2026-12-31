module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Division

/-! A geometric cut between buffered patches can be recombined while
preserving the compression identity against the same exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Plane.Local (rectangle)
open Recovery.Strong.Mesh (field)
open Equator.Loop.Time.Lower.Surface (fixed_test)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

open Product.Rows (Tracks referenceTable)

variable {F G P Q J L K : Set ℂ} {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

include hS hR he in
set_option maxHeartbeats 1400000 in
theorem merge (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0)
    (hm : Cover locals E M)
    (hF : Sweep.Window F) (hG : Sweep.Window G) (hP : Sweep.Window P) (hQ : Sweep.Window Q)
    (hp : IsOpen P) (hq : IsOpen Q) (hf : closure F ⊆ P) (hg : closure G ⊆ Q)
    (hd : Disjoint P Q) (hPD : P ∪ Q ⊆ D) (hpj : P ⊆ J) (hql : Q ⊆ L)
    (hcut : Grid.Division realize t K J L) (hY : Supported V t K Y) (hY' : Away V t D Y)
    (htP : Tracks ρ β μ π g (sites t alignedPose P))
    (htQ : Tracks ρ β μ π g (sites t alignedPose Q))
    (htF : Tracks ρ β μ π g (sites t alignedPose (P \ F)))
    (htG : Tracks ρ β μ π g (sites t alignedPose (Q \ G)))
    (htD : Tracks ρ β μ π g (sites t alignedPose (D \ (F ∪ G))))
    (hx : Active realize M β t Y F P) (hz : Active realize M β t Y G Q) :
    Active realize M β t Y (F ∪ G) D := by
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have h₁ := Product.Rows.screened r hS hR ht he alignedPose_cell hF hP hp hf htP
  have h₂ := Product.Rows.screened r hS hR ht he alignedPose_cell hG hQ hq hg htQ
  rw [aligned_diff hP hF] at htF
  rw [aligned_diff hQ hG] at htG
  rw [aligned_diff hD (hF.union hG),aligned_union hF hG] at htD
  have hcover : ∀ i, sites t alignedPose P i ∪ sites t alignedPose Q i ⊆ sites t alignedPose D i := by
    have h := sites_mono hD hPD t alignedPose
    rwa [aligned_union hP hQ] at h
  have hdis := sites_disjoint hP hQ hd t alignedPose
  unfold Active
  rw [aligned_union hF hG]
  filter_upwards [hx,hz,h₁,h₂,htF.digits r,htG.digits r,htD.digits r] with
    k hx' hz' h₁' h₂' hp' hq' hr'
  obtain ⟨hf',hlf⟩ := hx'
  obtain ⟨hg',hlg⟩ := hz'
  have hsu := (Supported.of_sites hv hP (Multiply.Rows.low_mem hv (referenceTable β hf' k))).mono hpj
  have hsv := (Supported.of_sites hv hQ (Multiply.Rows.low_mem hv (referenceTable β hg' k))).mono hql
  exact ⟨_,pair_local r hS hR hu hv ht he hf' hg' hdis hcover hi hD ho hDE hcyc hc hm
    hY' h₁' h₂' hp' hq' hr' (hcut.product hsu hsv hY hlf hlg)⟩

open Recovery.Plane.Local (rectangle)
open Surface.Plane (observe_mem realize_observe)

theorem single {u v : ℂ} (hP : Sweep.Window P)
    (hf : F ⊆ P) (hp : P ⊆ rectangle u v)
    (hm : locals (rectangle u v) ≤ M)
    (hY : Supported V t K Y) (hloc : Separates realize t (rectangle u v) K) :
    Active realize M β t Y F P := by
  have hsub := sites_mono hP hf t alignedPose
  filter_upwards with k
  let T := referenceTable β hsub k
  have hon := Multiply.Rows.low_on hv T
  refine ⟨hsub,?_,hloc ((Supported.of_sites hv hP (Multiply.Rows.low_mem hv T)).mono hp) hY⟩
  apply hm
  change pullback realize (Ultra.operator V T.family) ∈ _
  rw [realize_observe]
  refine observe_mem β hv (ht.mono_left hu)
    ⟨u,v,(rectangle_eq u v).symm.subset,Eventually.of_forall ?_⟩ hon
  intro p x hx
  exact (rectangle_eq u v).subset (hp
    ((fixed_test (t := t) hP p.1 p.2.1 x).mp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
