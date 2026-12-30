module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! Strong convergence of bounded readings outside a hole places
their limit in its exterior footprint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action

open Critical Filter MeasureTheory
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery.Plane.Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {U : Ultrafilter ℕ}

open Recovery.Strong
open Recovery.Plane
open Recovery.Plane.Transport
open Recovery.Plane.Hole.Pull (pull pull_ae pull_mem distance_sq)
open scoped RealInnerProductSpace

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hu : (U : Filter ℕ) ≤ atTop)
    {Y : Set ℂ} (hY : Opening.Regular ρ β μ π G a Y)

include r hu hY in
theorem strong_record {f : Field 2 → ℝ} (hf : MemLp f 2 μ.toMeasure) (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ Y)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)) :
    AEStronglyMeasurable[Footprint.J μ (closure Y)ᶜ] f μ.toMeasure := by
  let x := hf.toLp f
  let F i := pull (r.mesh i) (b i)
  have ht : Tendsto F U (𝓝 (embed r.field x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have he (i) : dist (F i) (embed r.field x) ^ 2 =
        ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ :=
      distance_sq (pull_ae (r.mesh i) (b i)) (embedded r.field hf.coeFn_toLp)
    simp_rw [← he] at hlim
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hlim.sqrt
  have hx : x ∈ Transport.record μ.toMeasure hY.limit := by
    refine Contact.weak (Opening.germ_limit (J := ⟨_,hY.limit⟩) r hY)
      (k := id) (tendsto_id.mono_left hu)
      (ht.norm.eventually_le_const (lt_add_one _)) ?_ ?_
    · filter_upwards [hstay] with i hi
      exact pull_mem (r.mesh i) (b i) (Equator.Plane.place '' (Contact.planePosition (a i) ⁻¹' Yᶜ))
        fun k hk => ⟨k.1,hi k hk,rfl⟩
    intro y
    simpa only [LinearIsometry.inner_map_map] using
      (tendsto_const_nhds (x := embed r.field y)).inner (𝕜 := ℝ) ht
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp hx).congr hf.coeFn_toLp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action
end
