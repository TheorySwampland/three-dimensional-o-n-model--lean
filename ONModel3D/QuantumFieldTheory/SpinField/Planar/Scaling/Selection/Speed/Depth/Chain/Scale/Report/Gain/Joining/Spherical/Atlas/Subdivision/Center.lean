module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control of the displacement from child centers to the
parent. Every fixed neighborhood in parent units receives a
positive fraction of all children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Filter Finset Real
open scoped Topology Classical

variable {n b : ℕ}

namespace Cell

theorem child_dist (u : Cell n) (i : Digit b) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ j, |offset (i j)| ≤ a) : dist (center (child u i)) (center u) ≤ 4*a/n := by
  have he : dist (pivot (child u i)) (pivot u) ≤ 2*(a/n) := by
    apply Atlas.dist_le (by positivity)
    intro j
    by_cases hj : j = u.1
    · subst j
      rw [show pivot (child u i) u.1 = _ from fixed (child u i),fixed]
      change |(if u.2.1 then (1:ℝ) else -1) - (if u.2.1 then 1 else -1)| ≤ _
      rw [sub_self,abs_zero]
      positivity
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [show pivot (child u i) (u.1.succAbove k) = _ from free (child u i) k,free]
    change |tick (subdivide n b (u.2.2 k,i k)) - tick (u.2.2 k)| ≤ _
    rw [tick_subdivide,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hi k) (by positivity)
  exact (reduce _ _).trans ((mul_le_mul_of_nonneg_left he two_pos.le).trans_eq (by ring))

theorem parent_dist (hb : 0 < b) (v : Cell (n*b)) :
    dist (center v) (center (parent hb v)) ≤ 2/n := by
  obtain ⟨⟨u,i⟩,rfl⟩ := (split n b).surjective v
  change dist (center (child u i)) (center (parent hb (child u i))) ≤ _
  rw [parent_child hb]
  exact (child_dist u i (by norm_num : (0:ℝ) ≤ 1/2) fun j => offset_bound _).trans_eq (by ring)

theorem near {c : ℝ} (hc : 0 < c) :
    ∃ κ > (0:ℝ), ∀ᶠ b : ℕ in atTop, ∃ S : Finset (Digit b), S.Nonempty ∧
      κ*b^3 ≤ (S.card:ℝ) ∧ ∀ (n : ℕ) (u : Cell n), ∀ i ∈ S,
        dist (center (child u i)) (center u) ≤ c/n := by
  let a := min (c/4) (1/4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(a/2)^3,by positivity,?_⟩
  filter_upwards [offsets ha (min_le_right ..)] with b h
  obtain ⟨S,hS,hk,hi⟩ := h
  refine ⟨S,hS,hk,fun n u i h => (child_dist u i ha.le (hi i h)).trans ?_⟩
  exact div_le_div_of_nonneg_right (by linarith only [show a ≤ c/4 from min_le_left ..])
    (Nat.cast_nonneg _)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
