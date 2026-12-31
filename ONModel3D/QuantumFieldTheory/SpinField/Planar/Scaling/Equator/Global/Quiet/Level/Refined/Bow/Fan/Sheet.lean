module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Definition
import Mathlib.Tactic.Linarith

/-! The sweep by unions and by intersections gives open, nested
regions. Their boundaries use only the two end circles and the two
concentric circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (belt widths)
open Transverse (Circles)

variable {θ d r s t : ℝ}

namespace Data

theorem outer (h : Data θ d r) (s t : ℝ) :
    upper (θ,r) d s t = someCap (score θ d r) s t := by
  ext x
  exact exists_congr fun u => and_congr_right fun _ => h.mem u

theorem inner (h : Data θ d r) (s t : ℝ) :
    lower (θ,r) d s t = eachCap (score θ d r) s t := by
  ext x
  exact forall_congr' fun u => forall_congr' fun _ => h.mem u

theorem outer_rim (h : Data θ d r) (s t : ℝ) :
    frontier (upper (θ,r) d s t) ⊆ support θ d r s t := by
  rw [h.outer]
  intro x hx
  obtain ⟨u,hu,hz,hm⟩ := frontier_some (continuous_score ..) hx
  exact touching h hu hz (.inl hm)

theorem inner_rim (h : Data θ d r) (s t : ℝ) :
    frontier (lower (θ,r) d s t) ⊆ support θ d r s t := by
  rw [h.inner]
  intro x hx
  obtain ⟨u,hu,hz,hm⟩ := frontier_each (continuous_score ..) hx
  exact touching h hu hz (.inr hm)

theorem boundaries (h : Data θ d r) (s t : ℝ) :
    Circles (support θ d r s t) := by
  have hr : 0 < size θ d r := by linarith only [h.range.1]
  exact ((Circles.sphere _ hr).union (Circles.sphere _ hr)).union
    ((Circles.sphere _ (add_pos hr h.offset_bounds.1)).union (Circles.sphere _
      (show 0 < size θ d r - offset θ d r by linarith only [h.range.1,h.offset_bounds.2])))

theorem bounded (h : Data θ d r) {u : ℝ} {x : ℂ}
    (hx : 0 ≤ score θ d r x u) : x ∈ ball 0 2 := by
  have hp : dist x (post θ d u r) ≤ size θ d r :=
    (sq_le_sq₀ dist_nonneg (show 0 ≤ size θ d r by linarith only [h.range.1])).mp
      (sub_nonneg.mp hx)
  refine mem_ball.mpr ((dist_triangle x (post θ d u r) _).trans_lt ?_)
  rw [dist_zero_right,h.norm]
  linarith only [hp,h.range.2,h.offset_bounds.2]

theorem next (h : Data θ d r) {v : ℝ} (hv : v ∈ widths) (he : r < v) {u : ℝ} {x : ℂ}
    (hx : 0 ≤ score θ d r x u) : x ∈ cap (θ,v) d u := by
  have k := Data.mk h.base h.turn hv
  rw [k.mem]
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos hx (div_pos (sub_pos.mpr he)
    (by norm_num : (0:ℝ) < 100))) (h.motion k he (h.bounded hx) u)

end Data

theorem upper_sheet (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (s t : ℝ) :
    Sheet (fun r => upper (θ,r) d s t) := by
  constructor
  · intro r hr
    rw [(Data.mk ht hd hr).outer]
    exact open_some (continuous_score ..) s t
  · rintro r hr x ⟨u,_,hx⟩
    have h := Data.mk ht hd hr
    exact h.bounded ((h.mem u).mp hx).le
  · intro r hr
    have h := Data.mk ht hd hr
    exact (h.boundaries s t).mono (h.outer_rim s t)
  · intro r hr v hv he x hx
    have h := Data.mk ht hd hr
    rw [h.outer] at hx
    obtain ⟨u,hu,hy⟩ := closure_some (continuous_score ..) hx
    exact ⟨u,hu,h.next hv he hy⟩
  rintro r hr x ⟨u,hu,hx⟩ a ha
  exact ⟨u,hu,(Data.mk ht hd hr).contract hx ha⟩

theorem lower_sheet (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (he : s ≤ t) :
    Sheet (fun r => lower (θ,r) d s t) := by
  constructor
  · intro r hr
    rw [(Data.mk ht hd hr).inner]
    exact open_each (continuous_score ..) s t
  · intro r hr x hx
    have h := Data.mk ht hd hr
    exact h.bounded ((h.mem s).mp (hx s (left_mem_Icc.mpr he))).le
  · intro r hr
    have h := Data.mk ht hd hr
    exact (h.boundaries s t).mono (h.inner_rim s t)
  · intro r hr v hv hl x hx u hu
    have h := Data.mk ht hd hr
    rw [h.inner] at hx
    exact h.next hv hl (closure_each (continuous_score ..) hx u hu)
  exact fun _ hr _ hx _ ha u hu => (Data.mk ht hd hr).contract (hx u hu) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
