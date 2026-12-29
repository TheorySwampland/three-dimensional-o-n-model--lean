module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Roof
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two shoulders of the patch see different faces. The jump
itself lies strictly between them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph

open Set

variable {R d v x : ℝ}

theorem frame_range (hR : 0 < R) (hd : 0 < d) (hu : d ≤ 24/25)
    (hx : |x-d*R| ≤ width R d/64 + 1/2048*width R d) : x ∈ Icc 0 (99*R/100) := by
  unfold width at hx
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  constructor
  · linarith only [hl,mul_pos hd hR]
  linarith only [hr,mul_le_mul_of_nonneg_right hu hR.le,hR]

theorem gap_small (hR : 0 < R) (hv : 0 ≤ v) (hd : 0 < d) (hu : d ≤ 24/25)
    (hm : min v d ≤ 1/10000000)
    (hx : |x-d*R| ≤ width R d/64 + 1/2048*width R d) :
    |roof R v x - arc R x| ≤ width R d/2 := by
  have hr := frame_range hR hd hu hx
  obtain ⟨hp,hq⟩ := roof_gap hR hv hr
  rw [abs_of_nonneg hp]
  refine hq.trans ?_
  unfold width at hx ⊢
  have hb : x ≤ 2*(d*R) := by linarith only [(abs_le.mp hx).2,mul_pos hd hR]
  rcases min_le_iff.mp hm with hm|hm
  · refine (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num : (0:ℝ) ≤ 20)).trans ?_
    linarith only [mul_le_mul hb hm hv (by positivity),mul_pos hd hR]
  refine (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ) ≤ 20)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hR]
  linarith only [pow_le_pow_left₀ hr.1 hb 2,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ d*R*R by positivity),mul_pos (mul_pos hd hR) hR]

theorem patch_height (hR : 0 < R) (hv : 0 ≤ v) (hd : 0 < d) (hu : d ≤ 24/25)
    (hm : min v d ≤ 1/10000000)
    (hx : |x-d*R| ≤ width R d/64 + 1/2048*width R d) :
    |patch R v d x - arc R (d*R)| ≤ width R d := by
  have h := frame_range hR hd hu hx
  have h₀ : |d*R| ≤ 99*R/100 := by
    rw [abs_of_pos (mul_pos hd hR)]
    linarith only [mul_le_mul_of_nonneg_right hu hR.le,hR]
  have h₁ := arc_lip hR (show |x| ≤ 99*R/100 by rw [abs_of_nonneg h.1]; exact h.2) h₀
  have h₂ : |patch R v d x - arc R x| ≤ width R d/2 := by
    rw [patch]
    split
    · exact gap_small hR hv hd hu hm hx
    rw [sub_self,abs_zero]
    unfold width
    positivity
  refine (abs_sub_le _ (arc R x) _).trans ?_
  linarith only [h₁,h₂,hx,show 0 < width R d by unfold width; positivity]

theorem frame (hR : 0 < R) (hv : 0 ≤ v) (hd : 0 < d) (hu : d ≤ 24/25)
    (hm : min v d ≤ 1/10000000) :
    Shoulder.Frame .curved 10000 (1/2048) (center R d) (width R d/64) (width R d)
      (patch R v d) := by
  have hL : 0 < width R d := by unfold width; positivity
  have hLR : width R d ≤ R := by
    unfold width
    linarith only [mul_le_mul_of_nonneg_right hu hR.le,hR]
  refine ⟨hL,by linarith only [hL],by linarith only [hL],?_,?_,?_⟩
  · exact fun _ hx => patch_height hR hv hd hu hm hx
  · apply regular_congr (f := arc R)
    · apply arc_regular hR hL hLR
      intro u hu'
      change u ∈ Icc (d*R-width R d/64-1/2048*width R d)
        (d*R-width R d/64+1/2048*width R d) at hu'
      have ht := frame_range (x := u) hR hd hu (abs_le.mpr
        ⟨by linarith only [hu'.1],by linarith only [hu'.2,hL]⟩)
      rw [abs_of_nonneg ht.1]
      exact ht.2
    intro u ht
    have he : u < d*R := by
      have hk := ht.2
      change u ≤ d*R-width R d/64+1/2048*width R d at hk
      linarith only [hk,hL]
    rw [patch,ite_eq_right he.not_ge]
  apply regular_congr (f := roof R v)
  · apply roof_regular hR hv hL hLR
    intro u hu'
    change u ∈ Icc (d*R+width R d/64-1/2048*width R d)
      (d*R+width R d/64+1/2048*width R d) at hu'
    exact frame_range hR hd hu (abs_le.mpr
      ⟨by linarith only [hu'.1,hL],by linarith only [hu'.2]⟩)
  intro u ht
  have he : d*R ≤ u := by
    have he := ht.1
    change d*R+width R d/64-1/2048*width R d ≤ u at he
    linarith only [he,hL]
  rw [patch,ite_eq_left he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph
end
