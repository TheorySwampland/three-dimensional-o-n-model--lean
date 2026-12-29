module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Localize

/-! Positivity on the initial cone generators follows from the measured
two-copy source, before imposing any spectral condition on that source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial (Good)
open Stress.Insertion.Radial.Buffer (mass)
open Dose.Neutral.Dipole (vacuum)
open Dose.Neutral.Fourier (cosine)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region)
open Angular.Double (wedge)
open scoped Topology InnerProductSpace

variable {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {n : ℕ} {a : Sheet}
    {R : Region a} {κ : Location → ℝ}

open Angular.Lattice (Zone)
variable {ι : Type*} {l : Filter ι} [l.NeBot] {A : Response.Data ι}
    {x : Dose.Leg.Magnetic K Δ}

theorem start (h : Response.Source l A x) (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4)
    (R : Region a) (hne : R.site.Nonempty) (hκ : Continuous κ)
    (hs : tsupport κ ⊆ interior R.site) (t : ℝ) :
    0 ≤ ⟪wedge (vacuum K Δ) x,Initial.start K Δ R κ t⟫_ℝ := by
  let X := wedge (vacuum K Δ) x
  let Z := Zone.ofRegion R
  let F := Response.cylinder Z (κ := plane Δ κ) x a.q t
  have he : F =ᶠ[𝓝 a.z] fun z => weight Δ z * ⟪X,startAt K Δ R κ t z⟫_ℝ := by
    filter_upwards [eventually_region R hne] with z hz
    rw [startAt_move K Δ R κ t hz]
    exact cylinder_eq p hu x (moveRegion R hz) hne hκ t
  have hf : ContinuousAt F a.z :=
    ((weight_continuous Δ a.good).mul
      (continuousAt_const.inner (𝕜 := ℝ) (start_continuous p hu R hne hκ t))).congr he.symm
  refine (mul_nonneg_iff_of_pos_left (weight_pos Δ a.good)).mp ?_
  rw [← cylinder_eq p hu x R hne hκ t]
  refine nonneg_at a.good hf ?_
  intro v hv hv₀ hv'
  have h₁ := plane_continuous Δ hκ (hs.trans interior_subset)
  have h₂ : tsupport (plane Δ κ) ⊆ Z.site := (plane_support Δ κ).trans (hs.trans interior_subset)
  exact ⟨(h.polynomial (Z := Z) (hκ := h₁) (q := a.q) p.geometry h₂ hv hv' t).integrable,
    h.polynomial_nonneg (Z := Z) (hκ := h₁) (q := a.q) p.geometry h₂ hv hv₀ hv' t⟩

theorem root (h : Response.Source l A x) (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4)
    {z : Copies K Δ} (hz : Initial.Root K Δ z) :
    0 ≤ ⟪wedge (vacuum K Δ) x,z⟫_ℝ := by
  cases hz with
  | basic a _ => exact basic h p.geometry a
  | start _ R hne hκ hs t => exact start h p hu R hne hκ hs t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
