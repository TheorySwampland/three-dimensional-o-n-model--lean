module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Separation of opposite signs gives a uniform bound throughout a
neighborhood of the two lists. The centers within either sign may be
repeated. Reflection preserves this separation for an exterior word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Collision.Ring (Wall factor factor_pos factor_antitone)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {w : Wall} {U V : List (Point 2)}

theorem close_gap (hd : U.Disjoint V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A U → Close δ B V →
      ∀ p ∈ A, ∀ q ∈ B, δ ≤ dist p q := by
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ U, ∀ y ∈ V, δ < dist x y / 3 := by
    refine (eventually_all_finite U.finite_toSet).mpr fun x hx =>
      (eventually_all_finite V.finite_toSet).mpr fun y hy => ?_
    have hxy : x ≠ y := by
      rintro rfl
      exact hd hx hy
    exact gt_mem_nhds (div_pos (dist_pos.mpr hxy) (by norm_num))
  obtain ⟨δ,hδ,hxy⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro A B hA hB p hp q hq
  obtain ⟨x,hx,hpx⟩ := hA.mem hp
  obtain ⟨y,hy,hqy⟩ := hB.mem hq
  rw [dist_comm] at hpx
  linarith only [hxy x hx y hy, hpx, hqy, dist_triangle4 x p q y]

theorem close_joint_bound (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hd : U.Disjoint V) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A U → Close δ B V →
      |joint ν z A B| ≤ M := by
  obtain ⟨δ,hδ,hs⟩ := close_gap hd
  have hc := factor_pos Δ hδ
  refine ⟨(U.length.factorial : ℝ) * factor Δ δ ^ U.length,
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hc _), δ, hδ, ?_⟩
  intro A B hA hB
  have he := hs A B hA hB
  have hab : A.Disjoint B := by
    intro p hp hq
    exact (lt_irrefl (0 : ℝ)) ((hδ.trans_le (he p hp p hq)).trans_eq (dist_self _))
  have hb (p) (hp : p ∈ A) (q) (hq : q ∈ B) : powerKernel Δ p q ≤ factor Δ δ * 1 := by
    rw [mul_one]
    have ht := he p hp q hq
    rw [dist_eq_norm] at ht
    exact factor_antitone (by linarith only [h.lower] : 0 < Δ) hδ (ht.trans (norm_le_radius _))
  rw [abs_of_nonneg (joint_nonneg h.toRegular hg hab)]
  simpa only [List.map_const', List.prod_replicate, one_pow, mul_one, hA.length_eq] using
    joint_weighted_power h hg hu hab (fun _ => factor Δ δ) (fun _ => 1)
      (fun _ => hc.le) (fun _ => zero_le_one) hb

theorem Exterior.bound (ho : Exterior w U V) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ) (hd : U.Disjoint V) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A U → Close δ B V →
      Exterior w A B → (A ++ B).Nodup → |outside ν z w A B| ≤ M := by
  obtain ⟨M,hM,δ,hδ,hb⟩ := close_joint_bound h hg hu (ho.mirror_disjoint hd)
  refine ⟨M,hM,δ,hδ,?_⟩
  intro A B hA hB hAB he
  rw [outside, ← joint_of_nodup h hg (hAB.mirror_nodup he)]
  exact hb _ _ ((hB.mirror w).append hA) ((hA.mirror w).append hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
