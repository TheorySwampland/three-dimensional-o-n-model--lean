module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One set of three support circles works for every region of the clipped pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

open scoped Classical

theorem covered (ha : Small a) (ht : θ ∈ belt) (hr : r ∈ widths) :
    ∃ K, Covers K a ∧ Marked K (V left a (θ,r)) ∧ Marked K (V right a (θ,r)) ∧
      Marked K (V rim a (θ,r)) := by
  let m := orbit (θ,r)
  let i := label m (center a r (r-delta)) (size a r (r-delta))
  let j := label m (center a r (r+delta)) (size a r (r+delta))
  let k := label m (floorPole a r) (floorSize a r)
  let K : Finset (ℂ × ℝ) := {i,j,k}
  have hx := lowerPlane ha hr
  have hy := upperPlane ha hr
  obtain ⟨hz,hb,hs⟩ := floor_disk ha hr
  have hm : m ∈ Icc (21/10) (24/10) := orbit_range ht hr
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hv {u : ℝ} (d : Plane a r u) : 1/100 ≤ dist (center a r u) (floorPole a r) := by
    have h := norm_le_norm_sub_add (floorPole a r) (center a r u)
    rw [dist_comm,dist_eq_norm]
    linarith only [hb.1,d.center_bound,h]
  have h₁ : a^3 ≤ dist i j := label_gap ha hm (centers_apart ha hr) _ _
  have h₂ : a^3 ≤ dist i k := label_gap ha hm (hv hx) _ _
  have h₃ : a^3 ≤ dist j k := label_gap ha hm (hv hy) _ _
  refine ⟨K,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact (Finset.card_insert_le ..).trans (by
      have h := Finset.card_insert_le j ({k} : Finset (ℂ × ℝ))
      rw [Finset.card_singleton] at h
      omega)

  · intro l hl
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact label_bounds ha hm (hx.center_bound.trans (by norm_num))
        ⟨hx.size_range.1,hx.size_range.2.trans (by norm_num)⟩
    · exact label_bounds ha hm (hy.center_bound.trans (by norm_num))
        ⟨hy.size_range.1,hy.size_range.2.trans (by norm_num)⟩
    exact label_bounds ha hm hb.2 ⟨(by norm_num : (44:ℝ)/100 ≤ 3).trans hs.1,hs.2⟩
  · intro l hl t ht hlt
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hl ht
    rcases hl with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
      first | exact (hlt rfl).elim | assumption | rwa [dist_comm]
  · change Marked K (m⁻¹ • cap a r (r-delta))
    rw [hx.disk]
    exact mark_ball hp (show i ∈ K by simp [K])
  · change Marked K (m⁻¹ • cap a r (r+delta))
    rw [hy.disk]
    exact mark_ball hp (show j ∈ K by simp [K])
  change Marked K (m⁻¹ • rim a r)
  rw [hz]
  exact mark_ball hp (show k ∈ K by simp [K])

theorem boundaries (ha : Small a) (ht : θ ∈ belt) (hr : r ∈ widths) :
    Terminal.Rim 3 100 a (V base a (θ,r)) ∧ Terminal.Rim 3 100 a (V left a (θ,r)) ∧
    Terminal.Rim 3 100 a (V top a (θ,r)) ∧ Terminal.Rim 3 100 a (V wide a (θ,r)) := by
  obtain ⟨K,H,hL,hR,hJ⟩ := covered ha ht hr
  have ho := (orbit_pos (z := (θ,r)) ⟨ht,hr⟩).ne'
  unfold V base wide top at *
  rw [smul_set_inter₀ (inv_ne_zero ho),smul_set_union,smul_set_union,
    smul_set_inter₀ (inv_ne_zero ho),smul_set_union]
  exact ⟨(hL.inter (hR.union hJ)).rim H,hL.rim H,(hR.union (hL.inter hJ)).rim H,
    (hL.union hR).rim H⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
