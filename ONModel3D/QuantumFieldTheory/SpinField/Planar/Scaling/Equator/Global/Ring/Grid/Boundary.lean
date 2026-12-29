module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Loop
import Mathlib.Tactic.Linarith

/-! On each side of the cut a point next to a missing tile is close
to a change of colour in the transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open Set Rim

variable {w h x y s g q : ℝ} {b : ℤ → ℤ → Prop}

private theorem choose_side (hg : 0 < g) (hw : g < w)
    (hx : |x|-w ≤ g/100) (hx' : -(g/100) < |x|-w)
    (hy : |x-y| < g/1000) :
    ∃ i : Bool, |x-(mark i:ℝ)*w| ≤ g/100 ∧
      |x-(mark i:ℝ)*w| < w/4 ∧ |y-(mark i:ℝ)*w| < w/4 := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, |x-(mark i:ℝ)*w| ≤ g/100 := by
    rcases le_or_gt 0 x with he|he
    · refine ⟨true,?_⟩
      rw [abs_of_nonneg he] at hx hx'
      simpa only [mark,ite_true,Int.cast_one,one_mul] using abs_le.mpr ⟨hx'.le,hx⟩
    refine ⟨false,?_⟩
    rw [abs_of_neg he] at hx hx'
    norm_num [mark]
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [hx']⟩
  refine ⟨i,hi,by linarith only [hg,hw,hi],?_⟩
  rw [abs_sub_comm x y] at hy
  exact (abs_sub_le y x _).trans_lt (by linarith only [hy,hi,hg,hw])

private theorem across (hg : 0 < g) (hw : g < w)
    (hx' : |x|-w ≤ g/100) (hy : |x-y| < g/1000) :
    |y| < 3*w/2 ∧ |x-y| < w/4 := by
  have he := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at he
  constructor <;> linarith only [hg,hw,hx',hy,he]

theorem boundary (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000) (hw : s ≤ w) (hh : s ≤ h)
    {z v : ℂ} (hz : z ∈ Loop.W q s w h (cells w h b))
    (hv : v ∉ cells w h b) (hd : ‖z-v‖ < gap q s/1000) :
    ∃ i : Key b, ‖z-point w h i.val‖ < gap q s := by
  have hg : 0 < gap q s := by unfold gap ρ; positivity
  have hgs : gap q s < s := by
    have hn := mul_le_mul_of_nonneg_right hu hs.le
    unfold gap ρ
    linarith only [hn,hs]
  have hd₁ : |z.re-v.re| < gap q s/1000 := (Complex.abs_re_le_norm (z-v)).trans_lt hd
  have hd₂ : |z.im-v.im| < gap q s/1000 := (Complex.abs_im_le_norm (z-v)).trans_lt hd
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hz.2
  obtain ⟨hx,hy⟩ := max_le_iff.mp hhi.le
  have hw' := hgs.trans_le hw
  have hh' := hgs.trans_le hh
  rcases lt_max_iff.mp hlo with hu|hu
  · obtain ⟨i,hi,h₁,h₂⟩ := choose_side hg hw' hx hu hd₁
    obtain ⟨h₃,h₄⟩ := across hg hh' hy hd₂
    have hp := (mem_u (z := z) (b := b) (hs.trans_le hw) (mark_eq i) h₁ hz.1.2.1).mp hz.1
    have hn := mt (mem_u (b := b) (z := v) (hs.trans_le hw) (mark_eq i) h₂ h₃).mpr hv
    obtain ⟨e,he,he'⟩ := crossing (hs.trans_le hh) hz.1.2.1 h₃ h₄ hp hn
    refine ⟨⟨(true,i,e),he⟩,(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
    change |z.re-(mark i:ℝ)*w| + |z.im-(mark e:ℝ)*h/2| < gap q s
    linarith only [hi,he',hd₂,hg]
  · obtain ⟨i,hi,h₁,h₂⟩ := choose_side hg hh' hy hu hd₂
    obtain ⟨h₃,h₄⟩ := across hg hw' hx hd₁
    have hp := (mem_v (z := z) (b := b) (hs.trans_le hh) (mark_eq i) h₁ hz.1.1).mp hz.1
    have hn := mt (mem_v (b := b) (z := v) (hs.trans_le hh) (mark_eq i) h₂ h₃).mpr hv
    obtain ⟨e,he,he'⟩ := crossing (hs.trans_le hw) hz.1.1 h₃ h₄ hp hn
    refine ⟨⟨(false,i,e),he⟩,(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
    change |z.re-(mark e:ℝ)*w/2| + |z.im-(mark i:ℝ)*h| < gap q s
    linarith only [hi,he',hd₁,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
