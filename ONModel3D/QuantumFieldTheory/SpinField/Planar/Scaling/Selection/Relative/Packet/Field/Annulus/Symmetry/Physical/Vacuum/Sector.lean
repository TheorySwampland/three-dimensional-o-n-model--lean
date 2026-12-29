module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Removal

/-! Below the two-leg cutoff, the internal half-turn fixed
sector consists of vacuum vectors. A centered vector in that
sector has no projection onto the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Stress.Shear (emptyWord pairing_empty)
open Stress.Shear.Positive (vacuum)
open Stress.Fusion.Odd.Layer (eventually_unit)
open Stress.Fusion.Odd.Vacuum (moment)
open Stress.Shear.Net.Window (empty empty_radial empty_raw empty_valid interior_of_valid)
variable (s : Field.Radial.System Q Δ)
variable (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {ν : Collision.State} (h : Sample ν (normalizedKernel Q)) {x : space Q Δ}

theorem half_vacuum :
    action s ho halfTurn (vacuum (normalizedKernel Q) Δ) = vacuum (normalizedKernel Q) Δ := by
  rw [vacuum,action_half,show emptyWord.length = 0 from rfl,pow_zero,one_smul]

include h in
theorem simple (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (hx : x ∈ Band (magneticExtension (normalizedKernel Q)) Δ p)
    (he : action s ho halfTurn x = x) :
    x = ⟪x,vacuum (normalizedKernel Q) Δ⟫ • vacuum (normalizedKernel Q) Δ := by
  apply inner_vector_ext
  intro w
  rw [real_inner_smul_left]
  rcases Nat.even_or_odd w.length with hw | hw
  · have hu := orthogonal s h hΔ hp w hw x hx
    rw [remainder,inner_sub_right,real_inner_smul_right] at hu
    rw [left s w,mul_comm]
    exact sub_eq_zero.mp hu
  rw [odd_inner s ho he w hw,odd_inner s ho (half_vacuum s ho) w hw,mul_zero]

include h in
theorem perp (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (he : action s ho halfTurn x = x)
    (hz : ⟪x,vacuum (normalizedKernel Q) Δ⟫ = 0) :
    x ∈ (Band (magneticExtension (normalizedKernel Q)) Δ p)ᗮ := by
  have := s.finite p
  let U := Band (magneticExtension (normalizedKernel Q)) Δ p
  have hi : action s ho halfTurn (U.starProjection x) = U.starProjection x := by
    rw [action_starProjection s ho p halfTurn x,he]
  have hf := simple s ho h hΔ hp (U.starProjection_apply_mem x) hi
  have hu : ⟪x,U.starProjection x⟫ = 0 := by
    rw [hf,real_inner_smul_right,hz,mul_zero]
  have ht := Submodule.starProjection_inner_eq_zero x _ (U.starProjection_apply_mem x)
  rw [inner_sub_left,hu,zero_sub,neg_eq_zero] at ht
  exact (Submodule.starProjection_apply_eq_zero_iff U).mp (inner_self_eq_zero.mp ht)

include h in
theorem decay (hΔ : 0 < Δ) (he : action s ho halfTurn x = x)
    (hz : ⟪x,vacuum (normalizedKernel Q) Δ⟫ = 0) (ht : UnitRadius t) :
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t x‖ ≤ t^(2*Δ) * ‖x‖ := by
  have hl : Tendsto (fun p : ℝ => t^p * ‖x‖) (𝓝[<] (2*Δ)) (𝓝 (t^(2*Δ) * ‖x‖)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl ht.1.ne') |>.continuousWithinAt
      (x := 2*Δ) (s := Set.Iio (2*Δ)) |>.tendsto).mul_const _
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < 2*Δ)] with p hp
  exact Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded hp.1.le ht
    (perp s ho h hΔ hp.2 he hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
end
