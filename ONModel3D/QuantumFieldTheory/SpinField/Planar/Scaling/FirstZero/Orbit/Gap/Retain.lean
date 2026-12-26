module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Retain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import Mathlib.Data.Finset.Max

/-! Choose a minimizing site on each finite patch and take its limit
along the sampled stage. The absorption inequality is applied to each
lattice before taking this limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter NonGaussian QFTInfra.Foundation
open Return (Tail)
open Collision.Gap (Setting patchAt edge gain deficit penalty retain)
open Cloud (Stage spot atom mesh_limit)
open Collision.Ring (factor)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {Γ : Ring.Gauge} {v y : Point 2} {u α C M t : ℝ}

private theorem select_zone (U : Tail) (D : Ring.Zone) (hD : 0 < D.width) (F : Stage → Site → ℝ) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ D.region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a : Stage in (stage U : Filter Stage), point a.2 (i a) ∈ D.region ∧
        D.shape (point a.2 (i a)) * F a (i a) ≤ D.sum a.2 (F a) := by
  have pick (a : Stage) := Finset.exists_min_image (D.sites a.2)
    (fun j => D.shape (point a.2 j) * F a j)
    (Finset.card_pos.mp (Ring.cube_card_pos a.2 D.center D.width))
  choose i hi hmin using pick
  have hin : ∀ᶠ a : Stage in (stage U : Filter Stage), point a.2 (i a) ∈ D.region :=
    ((mesh_limit.mono_left (cluster_le U)).eventually (D.in_region hD)).mono fun a ha => ha _ (hi a)
  have hm : D.region ∈ (stage U).map (fun a => point a.2 (i a)) := Ultrafilter.mem_map.mpr hin
  have hc : IsCompact D.region := isCompact_closedBall _ _
  obtain ⟨w, hw, ht⟩ := hc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ht
  refine ⟨i, w, hw, ht, hin.mono fun a ha => ⟨ha, ?_⟩⟩
  refine le_trans (Ring.avg_const a.2 D.center D.width _).symm.le ?_
  exact Ring.avg_mono (hmin a)

theorem retained_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Ring.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (patchAt Γ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a in (stage U : Filter Stage),
        let X := spot 0 a
        let V := spot v a
        let Y := spot y a
        let W := atom (i a)
        let K := Γ.kernel v (point a.2 (i a))
        let D := deficit ν z a.2 X X V Y
        t * deficit ν z a.2 X X V W * edge ν z a.2 Y W ≤
          K * (D + penalty M * Γ.rate 1 * t^2 * Γ.rate (α*u)) + D * edge ν z a.2 V W +
            2 * t^2 * edge ν z a.2 X W ^ 2 * edge ν z a.2 Y W := by
  have hd : 0 < (patchAt Γ v u α).width := div_pos hs.mul_pos (by norm_num)
  obtain ⟨i,w,hw,hi,hsel⟩ := select_zone U (patchAt Γ v u α) hd fun a j =>
    gain ν z a.2 (spot 0 a) (spot v a) (spot y a) (atom j)
  refine ⟨i,w,hw,hi,?_⟩
  filter_upwards [hsel,hs.upper_at h.control hC hr hc ht hsmall (cluster_le U) h.stage]
    with a hm hu
  dsimp only
  have hk := (hs.kernel_pos_at hm.1).le
  have hg := mul_le_mul_of_nonneg_left hm.2 hk
  rw [← mul_assoc, mul_comm (Γ.kernel _ _), hs.shape_mul_at hm.1, one_mul] at hg
  have hn (x) := (Cloud.cube_prob a.2 x a.1).1
  refine (retain h.free z a.2 (hn 0) (hn v) (hn y) (Cloud.atom_nonneg _) ht).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine (mul_le_mul_of_nonneg_left hg ht.le).trans ?_
  rw [mul_left_comm t]
  refine mul_le_mul_of_nonneg_left (hu.trans_eq ?_) hk
  unfold penalty
  ring

theorem retained (hs : Setting y v u α) (h : Sample ν S z μ Δ U)
    (hc : Ring.Capacity ν z Δ 256 M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (Collision.Gap.patch Δ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a in (stage U : Filter Stage),
        let X := spot 0 a
        let V := spot v a
        let Y := spot y a
        let W := atom (i a)
        let K := powerKernel Δ v (point a.2 (i a))
        let D := deficit ν z a.2 X X V Y
        t * deficit ν z a.2 X X V W * edge ν z a.2 Y W ≤
          K * (D + penalty M * t^2 * factor Δ (α*u)) + D * edge ν z a.2 V W +
            2 * t^2 * edge ν z a.2 X W ^ 2 * edge ν z a.2 Y W := by
  have hr : (Ring.homogeneous Δ).Comparable (α*u) 256 :=
    Ring.Gauge.Comparable.mono (h.toRegular.comparable hs.mul_pos) (by norm_num)
  have h₁ : (Ring.homogeneous Δ).rate 1 = 1 := Real.one_rpow _
  have he := retained_at hs h.general le_rfl hr hc.general ht hsmall
  rw [h₁, mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
