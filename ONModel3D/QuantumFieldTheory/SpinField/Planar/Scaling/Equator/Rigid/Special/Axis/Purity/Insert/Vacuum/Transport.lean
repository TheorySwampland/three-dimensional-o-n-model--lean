module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Scaling a future word and shrinking the profiles can be done in
either order. This gives the dilation action on a monic table and
puts its vacuum vector in the magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Recovery.Plane (futureSpace project space)
open Radial.Element (Admissible)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Critical.Interaction (Scales)
open Equator.Quiet.Level (Keeps)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest scaleField_apply)
open UniqueCFT.Geometry.Wedge (Motion)
open Collision.Split (bump bump_at)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex


variable {s a ρ : ℝ}

theorem scaled_point (hs : 0 < s) {x : Location} (hx : x ∈ ball 0 ρ) :
    s • x ∈ ball 0 (s * ρ) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hs

theorem scaled_clearance (hs : 0 < s) (ha : 16 * ρ < a) :
    16 * (s * ρ) < s * a := by
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left ha hs

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends

variable (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {Δ : ℝ} (hd : Scales g.Q Δ) (hs : 0 < s)

include hn

set_option maxHeartbeats 900000 in
theorem transport_monic {J : space g.Q →ₗᵢ[ℂ] H} (hj : Radial.Element.SmoothVacuum g hW J)
    {V : Motion H} (hV : ∀ x, V (J x) = J ((scale_keeps hd hs).act x))
    {m : ℕ} (l : Fin m → Fin 2) {z : Fin m → Location} (hz : Function.Injective z)
    (hv : ∀ i, z i ∈ ball 0 ρ) (hρ : 0 < ρ) (ha : 16 * ρ < a) :
    g.op hW g.cell (monic l z) a a Ω ∈ Set.range J ∧
    V (g.op hW g.cell (monic l z) a a Ω) =
      g.op hW g.cell (stretch Δ s (monic l z)) (s*a) (s*a) Ω := by
  let F (j : ℕ) (i : Fin m) := bump (raised a z i) j
  have hb (j i) : IsUnitBumpAt (F j i) (raised a z i) (Rotation.radius j) := bump_at _ _
  have ht := strong g hW hn hj l hz hv hρ ha Rotation.radius_tendsto hb
  have hc : (factor g.Q m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos g m).ne'
  constructor
  · obtain ⟨x, hx⟩ := J.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto ht
      (.of_forall fun _ => Set.mem_range_self _)
    refine ⟨(factor g.Q m : ℂ)⁻¹ • x, ?_⟩
    rw [map_smul, hx, inv_smul_smul₀ hc]
  · let w := (fun x : Location => s • x) ∘ z
    have hi : Function.Injective w := (smul_right_injective Location hs.ne').comp hz
    have hw (i) : w i ∈ ball 0 (s * ρ) := scaled_point hs (hv i)
    have hb' (j i) : IsUnitBumpAt ((profile hs ∘ F j) i) (raised (s*a) w i) (s * Rotation.radius j) := by
      have he : raised (s*a) w i = s • raised a z i := by
        rw [raised, raised, smul_add, smul_smul]
        rfl
      rw [he]
      exact profile_bump hs (hb j i)
    have hr : Tendsto (fun j => s * Rotation.radius j) atTop (𝓝 0) := by
      simpa only [mul_zero] using Rotation.radius_tendsto.const_mul s
    have ht' := strong g hW hn hj l hi hw (mul_pos hs hρ) (scaled_clearance hs ha) hr hb'
    have he := tendsto_nhds_unique_of_eventuallyEq
      ((V.continuous.tendsto _).comp ht) (ht'.const_smul (((s ^ Δ) ^ m : ℝ) : ℂ))
      (Eventually.of_forall fun j => by
        dsimp only [Function.comp_apply]
        rw [hV, packet_scale hs g hd, map_smul])
    rw [map_smul, smul_comm (((s ^ Δ) ^ m : ℝ) : ℂ)] at he
    rw [stretch, push_monic, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      g.op_smul hW g.follows_cell (mul_pos hs hρ).le (clean_monic l hi hw)
        (scaled_clearance hs ha) (scaled_clearance hs ha), _root_.smul_apply]
    exact smul_right_injective H hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
