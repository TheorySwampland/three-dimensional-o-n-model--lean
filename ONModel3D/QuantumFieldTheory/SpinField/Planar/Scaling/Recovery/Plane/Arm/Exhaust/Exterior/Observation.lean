module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! Physical support of aligned angle tables and its preservation
when a strongly converging exterior table is read as a weak observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics Set UniqueCFT.Entropy
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization)
open Equator.Plane (place)
open Equator.Contact.Outer.Multiply (alignedPose)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Footprint.Exterior (observations)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (distance_sq pull pull_ae pull_mem)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Strong.Mesh (field)
open scoped Topology RealInnerProductSpace

/-- A site in the finite aligned window is exactly a site whose physical
position is in that window. -/
theorem mem_aligned {t : ℕ → ℝ} {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {D : Set ℂ} (hD : Sweep.Window D) (i : ℕ) (x : Sweep.Site) :
    x ∈ Equator.Contact.Outer.sites t alignedPose D i ↔ planePosition (a i) x ∈ D := by
  let N := Real.exp (t i)
  have hN : 0 < N := Real.exp_pos _
  change x ∈ Sweep.sites (1,0) (Sweep.magnify N D) ↔ planePosition (a i) x ∈ D
  rw [Sweep.mem_sites (hD.magnify hN).bounded]
  have hx : Sweep.position (1,0) x = Sweep.embed x := by simp [Sweep.position]
  have hp : planePosition (a i) x = N⁻¹ • Sweep.position (1,0) x := by
    rw [Equator.Contact.Outer.planePosition_eq,he i,hx]
  rw [hp]
  constructor
  · rintro ⟨y,hy,hxy⟩
    change N • y = Sweep.position (1,0) x at hxy
    rw [← hxy,inv_smul_smul₀ hN.ne']
    exact hy
  · intro h
    exact ⟨_,h,smul_inv_smul₀ hN.ne' _⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- A strong coupled limit of tables supported outside the hole is a weak
observation of the same original exterior site record. -/
theorem observations_of_exterior_tables (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    {h : Field 2 → ℝ} (hf : MemLp h 2 μ.toMeasure) {U : Ultrafilter ℕ}
    {Y : Set ℂ} (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∉ Y)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - h (G ξ))^2 ∂ρ) U (𝓝 0)) :
    hf.toLp h ∈ observations r U (fun i => sites (a i) Yᶜ) := by
  let f i := pull (r.mesh i) (b i)
  let X := embed r.field (hf.toLp h)
  have hd (i : ℕ) : dist (f i) X ^ 2 =
      ∫ ξ, ((b i).value (π i ξ) - h (G ξ))^2 ∂ρ :=
    distance_sq (pull_ae (r.mesh i) (b i)) (embedded r.field hf.coeFn_toLp)
  have hd₀ : Tendsto (fun i => dist (f i) X ^ 2) U (𝓝 0) :=
    hlim.congr fun i => (hd i).symm
  have ht : Tendsto f U (𝓝 X) := tendsto_iff_dist_tendsto_zero.mpr <| by
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hd₀.sqrt
  have hb (i : ℕ) : ‖f i‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (f := f i) zero_le_one
      ((pull_ae (r.mesh i) (b i)).mono fun ξ hξ => by
        rw [hξ,Function.comp_apply,Real.norm_eq_abs]
        exact (b i).le_one _)
    simpa [measureUnivNNReal] using h
  refine ⟨f,1,.of_forall hb,?_,fun y => ?_⟩
  · filter_upwards [hstay] with i hi
    exact pull_mem (r.mesh i) (b i) (sites (a i) Yᶜ) fun j hj => ⟨j.1,hi j hj,rfl⟩
  · rw [← (embed r.field).inner_map_map y (hf.toLp h)]
    exact tendsto_const_nhds.inner ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust
end
