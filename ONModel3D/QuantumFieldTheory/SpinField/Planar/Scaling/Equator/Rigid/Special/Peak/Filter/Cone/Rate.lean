module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Bend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strong right derivatives of motions at the identity. The product
rule only needs a uniform contraction on the outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : ℝ → H →L[ℂ] H} {x y z v : H}

structure Initial (A : ℝ → H →L[ℂ] H) : Prop where
  contract : ∀ t > 0, ∀ x, ‖A t x‖ ≤ ‖x‖
  strong : ∀ x, Tendsto (fun t => A t x) (𝓝[>] 0) (𝓝 x)

def Rate (A : ℝ → H →L[ℂ] H) (x y : H) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (A t x - x)) (𝓝[>] 0) (𝓝 y)

namespace Initial

theorem moving (ha : Initial A) {ι : Type*} {u : Filter ι} {q : ι → ℝ} {Y : ι → H}
    (hq : Tendsto q u (𝓝[>] 0)) (hy : Tendsto Y u (𝓝 y)) :
    Tendsto (fun i => A (q i) (Y i)) u (𝓝 y) := by
  refine ((ha.strong y).comp hq).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by
      simpa only [dist_self] using (tendsto_const_nhds (x := y)).dist hy))
  filter_upwards [hq.eventually self_mem_nhdsWithin] with i hi
  rw [Function.comp_apply, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ha.contract _ hi _

theorem combine (ha : Initial A) (hb : Initial B) :
    Initial (fun t => (A t).comp (B t)) where
  contract t ht x := (ha.contract t ht (B t x)).trans (hb.contract t ht x)
  strong x := ha.moving tendsto_id (hb.strong x)

end Initial

namespace Rate

theorem unique (h : Rate A x y) (h' : Rate A x z) : y = z :=
  tendsto_nhds_unique h h'

theorem congr (h : Rate A x y) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), A t x = B t x) :
    Rate B x y := by
  unfold Rate at *
  refine h.congr' ?_
  filter_upwards [he] with t ht
  rw [ht]

theorem sum (h : Rate A x y) (h' : Rate A z v) : Rate A (x+z) (y+v) := by
  unfold Rate at *
  refine (h.add h').congr fun t => ?_
  rw [map_add, ← smul_add]
  congr 1
  abel

theorem multiply (h : Rate A x y) (c : ℂ) : Rate A (c • x) (c • y) := by
  unfold Rate at *
  refine (h.const_smul c).congr fun t => ?_
  rw [map_smul, ← smul_sub, smul_comm]

theorem origin (A : ℝ → H →L[ℂ] H) : Rate A 0 0 := by
  unfold Rate
  simpa only [map_zero, sub_zero, smul_zero] using
    (tendsto_const_nhds (x := (0:H)) (f := 𝓝[>] (0:ℝ)))

theorem inner_right (h : Rate A x y) (z : H) :
    Tendsto (fun t : ℝ => ⟪z, t⁻¹ • (A t x - x)⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪z,y⟫_ℂ) :=
  tendsto_const_nhds.inner h

theorem inner_left (h : Rate A x y) (z : H) :
    Tendsto (fun t : ℝ => ⟪t⁻¹ • (A t x - x),z⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪y,z⟫_ℂ) :=
  Filter.Tendsto.inner h tendsto_const_nhds

theorem product (h : Rate A x y) (h' : Rate B x z) (ha : Initial A) :
    Rate (fun t => (A t).comp (B t)) x (y+z) := by
  unfold Rate at *
  refine (h.add (ha.moving tendsto_id h')).congr fun t => ?_
  change t⁻¹ • (A t x - x) + A t (t⁻¹ • (B t x - x)) = t⁻¹ • (A t (B t x) - x)
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_add]
  congr 1
  abel

theorem recover (h : Rate C x v) (h' : Rate B x z) (ha : Initial A)
    (he : ∀ t > (0:ℝ), C t x = A t (B t x)) : Rate A x (v-z) := by
  unfold Rate at *
  refine (h.sub (ha.moving tendsto_id h')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t⁻¹ • (C t x - x) - A t (t⁻¹ • (B t x - x)) = t⁻¹ • (A t x - x)
  rw [he t ht, ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_sub]
  congr 1
  abel

theorem change (h : Rate A x y) {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0))
    (hc : Tendsto (fun t => f t/t) (𝓝[>] 0) (𝓝 c)) :
    Rate (fun t => A (f t)) x (c • y) := by
  unfold Rate at *
  refine (hc.smul (h.comp hf)).congr' ?_
  filter_upwards [hf.eventually self_mem_nhdsWithin] with t ht
  have hp : 0 < f t := ht
  rw [Function.comp_apply, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

theorem half (h : Rate A x y) : Rate (fun t => A (t/2)) x ((1/2:ℝ) • y) := by
  refine h.change (f := fun t => t/2) ?_ ?_
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_div] using ht.div_const 2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos ht two_pos
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  field_simp

theorem through (h : Rate A x y) (U : H →L[ℂ] H)
    (hU : ∀ t > (0:ℝ), U (A t x) = A t (U x)) : Rate A (U x) (U y) := by
  unfold Rate at *
  refine ((U.continuous.tendsto _).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub, hU t ht]

theorem symmetric (h : Rate A x y) (h' : Rate A z v)
    (ha : ∀ t > (0:ℝ), ∀ u w, ⟪u,A t w⟫_ℂ = ⟪A t u,w⟫_ℂ) : ⟪x,v⟫_ℂ = ⟪y,z⟫_ℂ := by
  refine tendsto_nhds_unique (h'.inner_right x) ((h.inner_left z).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sub_left, inner_sub_right,
    ha t ht]

theorem swap {xA xB yA yB : H}
    (h₁ : Rate A x xA) (h₂ : Rate A y yA) (h₃ : Rate B x xB) (h₄ : Rate B y yB)
    (ha : ∀ t > (0:ℝ), ∀ u w, ⟪u,A t w⟫_ℂ = ⟪A t u,w⟫_ℂ)
    (hb : ∀ t > (0:ℝ), ∀ u w, ⟪u,B t w⟫_ℂ = ⟪B t u,w⟫_ℂ)
    (hc : ∀ t > (0:ℝ), ∀ s > (0:ℝ), A t (B s x) = B s (A t x)) :
    ⟪xA,yB⟫_ℂ = ⟪xB,yA⟫_ℂ := by
  refine tendsto_nhds_unique (h₁.inner_left yB) ((h₂.inner_right xB).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh := (h₃.through (A t) (hc t ht)).symmetric h₄ hb
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sub_left, inner_sub_right,
    hh, h₃.symmetric h₄ hb, ha t ht]

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
