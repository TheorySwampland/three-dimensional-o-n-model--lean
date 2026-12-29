module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Transfer

/-! Take the positive dyadic endpoint to the true ground layer
at a fixed smearing width. Both signed coefficients use a single
reflected square, with the same source in each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint

open Filter
open scoped Topology InnerProductSpace

open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress Stress.Geometry Stress.Insertion.Radial
open Stress.Fusion.Odd
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (shot unitAxis shot_axis flow_centered)
open Correlation (tick tick_unit tick_weight)
open Reheat.Reconstruction.Moment (weight_pow)
open Recurrence (Orbit orbit Growth Gram)
open Channel (ground)
variable {K : Kernel 2} {Δ e t J : ℝ}
    (h : Dose.Leg.Geometry K Δ) (hf : Channel.Floor K Δ e) (he : 0 < e)
    (ht : 0 < t) (hu : t < 1)

open Expansion (Admissible Lift)
variable {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Magnetic K Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {v w y : ℕ → Magnetic K Δ} {z : Magnetic K Δ}

structure Reflected (K : Kernel 2) (Δ e t : ℝ) (w : ℕ → Magnetic K Δ) : Prop where
  bound : ∃ v, Gram (seed K Δ e t) v w ∧ Growth v ((2:ℝ)^e)

theorem Reflected.tendsto (hw : Reflected K Δ e t w)
    (hb : FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension K) Δ J))
    (hd : 2*e < J) (ht : 0 < t) (hu : t < 1) (he : 0 < e)
    (h : Dose.Leg.Geometry K Δ) (hf : Channel.Floor K Δ e) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  obtain ⟨v,hg,hv⟩ := hw.bound
  exact transfer h hf he ht hu hb hd hg hv

theorem compress (hb : FiniteDimensional ℝ
    (Stress.Insertion.Radial.Band (magneticExtension K) Δ J))
    (hd : 2*e < J) (ht : 0 < t) (hu : t < 1) (he : 0 < e)
    (h : Dose.Leg.Geometry K Δ) (hf : Channel.Floor K Δ e)
    (hy : Tendsto y atTop (𝓝 z)) (hw : Reflected K Δ e t w)
    (hp : ∀ᶠ n in atTop, ∀ a : ℝ, Admissible f R
      (seed K Δ e t n + (2*a) • y n + a^2 • w n)) :
    ∃ u, ∀ a : ℝ, Admissible f R (ground h e + (2*a) • z + a^2 • u) := by
  obtain ⟨u,hu'⟩ := hw.tendsto hb hd ht hu he h hf
  refine ⟨u,fun a => Admissible.closed
    (((limit h hf he ht hu).add (hy.const_smul (2*a))).add (hu'.const_smul (a^2))) ?_⟩
  exact hp.mono fun n hn => hn a

theorem pencil {x u A : Magnetic K Δ} {β : Magnetic K Δ → ℝ}
    (hz : ⟪x,A⟫_ℝ = β x)
    (h : ∀ ε > (0:ℝ), ∃ v w, ‖v-A‖ ≤ ε ∧
      ∀ t : ℝ, Admissible f R (u + (2*t) • v + t^2 • w))
    (hx : ∀ z, Admissible f R z → 0 ≤ ⟪x,z⟫_ℝ) :
    Wedge.Tangent ⟪x,u⟫_ℝ (β x) := by
  rw [← hz]
  refine Expansion.Tangential.read (b := fun y => ⟪y,A⟫_ℝ) ?_ hx
  intro ε he
  obtain ⟨v,w,hv,hw⟩ := h _ he
  refine ⟨v,w,fun y => ?_,hw⟩
  rw [← inner_sub_right,mul_comm ε]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint
end
