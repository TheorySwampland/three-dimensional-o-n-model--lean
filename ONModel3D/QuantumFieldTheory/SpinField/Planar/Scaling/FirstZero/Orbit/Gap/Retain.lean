module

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
open Collision.Gap (Setting edge gain deficit penalty retain)
open Cloud (Stage spot atom mesh_limit)
open Collision.Ring (factor)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {v y : Point 2} {u α M t : ℝ}

private theorem kernel_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ powerKernel Δ x y :=
  Real.rpow_nonneg ((norm_nonneg _).trans (norm_le_radius _)) _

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

private theorem select_patch (U : Tail) (hS : Setting y v u α)
    (Δ : ℝ) (F : Stage → Site → ℝ) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (Collision.Gap.patch Δ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a : Stage in (stage U : Filter Stage),
        F a (i a) ≤ powerKernel Δ v (point a.2 (i a)) * (Collision.Gap.patch Δ v u α).sum a.2 (F a) := by
  have hd : 0 < (Collision.Gap.patch Δ v u α).width := div_pos hS.mul_pos (by norm_num)
  obtain ⟨i, w, hw, ht, hm⟩ := select_zone U (Collision.Gap.patch Δ v u α) hd F
  refine ⟨i, w, hw, ht, ?_⟩
  filter_upwards [hm] with a ha
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha.2 (kernel_nonneg Δ v _))
  rw [← mul_assoc, mul_comm (powerKernel _ _ _), hS.shape_mul ha.1, one_mul]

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
  obtain ⟨i,w,hw,hi,hsel⟩ := select_patch U hs Δ fun a j =>
    gain ν z a.2 (spot 0 a) (spot v a) (spot y a) (atom j)
  refine ⟨i,w,hw,hi,?_⟩
  filter_upwards [hsel,(hs.upper h.toRegular h.grid hc ht hsmall).filter_mono (cluster_le U)]
    with a hm hu
  dsimp only
  have hn (x) := (Cloud.cube_prob a.2 x a.1).1
  refine (retain h.free z a.2 (hn 0) (hn v) (hn y) (Cloud.atom_nonneg _) ht).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
  rw [mul_left_comm t]
  refine mul_le_mul_of_nonneg_left (hu.trans_eq ?_) (kernel_nonneg Δ v _)
  unfold penalty
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
