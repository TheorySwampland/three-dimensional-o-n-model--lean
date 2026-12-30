module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An upper bound on the norm of each predicted test vector,
together with recovery of the limiting subspace, gives strong convergence.
Projection of the orthogonal component tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open UniqueCFT.Entropy.Kosaki (GermLimit GermRecovery projection_tendsto_of_dense projection_dist_le)
open Submodule
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

theorem smaller {A B : Submodule ℝ E} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (h : A ≤ B) (x : E) : ‖A.starProjection x‖ ≤ ‖B.starProjection x‖ := by
  have he : A.starProjection (B.starProjection x) = A.starProjection x :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x
  rw [← he]
  exact A.norm_starProjection_apply_le _

theorem upper {x : E} {v : ℕ → H} (hv : Tendsto v atTop (𝓝 (J x)))
    {S : ℕ → Submodule ℝ E} [∀ k, (S k).HasOrthogonalProjection]
    (hs : Tendsto (fun k => (S k).starProjection x) atTop (𝓝 (P.starProjection x)))
    {ε : ℝ} (hε : 0 < ε)
    {W : ℕ → Submodule ℝ H} [∀ n, (W n).HasOrthogonalProjection]
    (hw : ∀ᶠ n in atTop, dist ((Q n).starProjection (v n)) ((W n).starProjection (v n)) ≤ ε/4)
    (hb : ∀ k, ∀ᶠ n in atTop, ‖(W n).starProjection (v n)‖ ≤ ‖(S k).starProjection x‖ + ε/4) :
    ∀ᶠ n in atTop, ‖(Q n).starProjection (J x)‖ ≤ ‖P.starProjection x‖ + ε := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨k,hk⟩ := (hs.norm.eventually_lt_const (lt_add_of_pos_right _ hd)).exists
  filter_upwards [Metric.tendsto_nhds.mp hv _ hd,hw,hb k] with n hn hq hW
  have he := (dist_triangle ((Q n).starProjection (J x)) ((Q n).starProjection (v n))
    ((W n).starProjection (v n))).trans (add_le_add (projection_dist_le (Q n) (J x) (v n)) hq)
  rw [dist_comm (J x)] at he
  have hm := dist_triangle ((Q n).starProjection (J x)) ((W n).starProjection (v n)) 0
  rw [dist_zero_right,dist_zero_right] at hm
  linarith only [hn,he,hm,hW,hk]

theorem limit {D : Set E} (hd : Dense D)
    (hr : GermRecovery J P Q)
    (h : ∀ y ∈ D, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ‖(Q n).starProjection (J y)‖ ≤ ‖P.starProjection y‖ + ε) :
    GermLimit J P Q := by
  intro u x hu
  refine projection_tendsto_of_dense dense_univ (fun z _ => ?_) hu
  let w := z - P.starProjection z
  have hw : P.starProjection w = 0 := by
    rw [show w = z - P.starProjection z from rfl,map_sub,
      starProjection_eq_self_iff.mpr (P.starProjection_apply_mem z),sub_self]
  have ht : Tendsto (fun n => (Q n).starProjection (J w)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he : 0 < ε/4 := by positivity
    obtain ⟨y,hy,hD⟩ := Metric.dense_iff.mp hd w _ he
    have hy' : dist y w < ε/4 := hy
    have hp := (projection_dist_le P y w).trans_lt hy'
    rw [hw,dist_zero_right] at hp
    filter_upwards [h y hD _ he] with n hn
    refine (dist_triangle _ ((Q n).starProjection (J y)) _).trans_lt ?_
    have hd' := projection_dist_le (Q n) (J w) (J y)
    rw [J.dist_map,dist_comm w y] at hd'
    rw [dist_zero_right]
    linarith only [hd',hp,hn,hy',hε]
  simpa only [w,map_sub,sub_add_cancel,zero_add] using
    ht.add (hr _ (P.starProjection_apply_mem z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink
end
