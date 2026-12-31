module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Embed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! A single smooth partition of unity on the compact sphere.
Reflection symmetrization is performed on each pair separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Function (HasTemperateGrowth)
open Metric Set
open scoped Manifold
namespace Resolution

variable (s : Resolution) (m : ℕ)


structure Window where
  χ : Fin (s.count m) → Point 2 → ℝ
  growth : ∀ i, HasTemperateGrowth (χ i)
  nonneg : ∀ i x, 0 ≤ χ i x
  total : ∀ x, ∑ i, χ i x = 1
  reflects : ∀ i x, χ (s.pair m i) (Collision.Mirror.point (1/2) x) = χ i x
  near : ∀ i x, χ i x ≠ 0 → dist (embed x) (s.center m i) < s.fine m

theorem flip_growth : HasTemperateGrowth flip := by
  let L : Space →ₗ[ℝ] Space :=
    { toFun := flip
      map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [flip,hi,add_comm]
      map_smul' c x := flip_smul c x }
  exact L.toContinuousLinearMap.hasTemperateGrowth

theorem window_exists : Nonempty (Window s m) := by
  let W (i : Fin (s.count m)) := ball (s.center m i) (s.fine m)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space)
    (isClosed_sphere (x := (0:Space)) (ε := 1)) W (fun _ => isOpen_ball)
    fun x hx => by
      obtain ⟨i,hi⟩ := s.dense m (show ‖x‖ = 1 by simpa using hx)
      exact mem_iUnion.mpr ⟨i,hi⟩
  have htotal (x : Space) (hx : ‖x‖ = 1) : ∑ i, p i x = 1 :=
    p.sum_finsupport' x (by simpa using hx) (Finset.subset_univ _)
  have hg (i) : HasTemperateGrowth (p i : Space → ℝ) := by
    have hK : HasCompactSupport (p i : Space → ℝ) :=
      (isCompact_closedBall (s.center m i) (s.fine m)).of_isClosed_subset
        (isClosed_tsupport _) ((hp i).trans ball_subset_closedBall)
    exact hK.hasTemperateGrowth (p i).contMDiff.contDiff
  let χ (i : Fin (s.count m)) (x : Point 2) :=
    (p i (embed x) + p (s.pair m i) (flip (embed x))) * (1/2:ℝ)
  refine ⟨⟨χ,fun i => ?_,fun i x => ?_,fun x => ?_,fun i x => ?_,fun i x hx => ?_⟩⟩
  · exact ((hg i |>.comp embed_growth).add
      ((hg _).comp (flip_growth.comp embed_growth))).mul (HasTemperateGrowth.const _)
  · exact mul_nonneg (add_nonneg (p.nonneg _ _) (p.nonneg _ _)) (by norm_num)
  · unfold χ
    rw [← Finset.sum_mul,Finset.sum_add_distrib,htotal _ (embed_norm x),
      Equiv.sum_comp (s.pair m) (fun i => p i (flip (embed x))),
      htotal _ ((flip_norm _).trans (embed_norm _))]
    norm_num
  · unfold χ
    rw [embed_reflect,s.square m,flip_twice,add_comm]
  · by_contra hh
    have h₁ : p i (embed x) = 0 := by
      by_contra hn
      exact hh (hp i (subset_tsupport _ hn))
    have h₂ : p (s.pair m i) (flip (embed x)) = 0 := by
      by_contra hn
      have hm : dist (flip (embed x)) (s.center m (s.pair m i)) < s.fine m :=
        hp _ (subset_tsupport _ hn)
      rw [center_pair,flip_dist] at hm
      exact hh hm
    exact hx (by simp [χ,h₁,h₂])

def window : Window s m := (window_exists s m).some

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
