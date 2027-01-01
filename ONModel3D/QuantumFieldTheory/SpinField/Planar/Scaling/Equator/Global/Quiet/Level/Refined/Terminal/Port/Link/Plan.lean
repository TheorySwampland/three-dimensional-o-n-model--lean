module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Link.Missing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Link.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prepare the outer and inner great-circle comparisons from the same missing cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Metric Real
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (size offset post unit)
open scoped Pointwise

variable {θ r d s t u w h p : ℝ} {F E : Set ℂ}

theorem links (ht : θ ∈ belt) (hw : w ∈ tiny) (hd : d ∈ Icc (w/10) w) :
    Plan θ w (fun r => Bow.join (θ,r) d π 0)
      (fun r => Bow.arm (θ,r) d π ∪ Bow.arm (θ,r) d 0) ∧
    Plan θ w (fun r => Bow.cap (θ,r) 0 0 ∩ Bow.join (θ,r) d π 0)
      (fun r => Bow.cap (θ,r) 0 0) := by
  have h₀ : d ∈ Ioc 0 (1/1000) := ⟨by linarith only [hw.1,hd.1],
    hd.2.trans (hw.2.trans (by norm_num))⟩
  have hv := visible_pole (d := 0) (by norm_num)
  have ha : π/2+π/2 = π := by ring
  have hb : π/2-π/2 = 0 := by ring
  have hi (r : ℝ) :
      Bow.arm (θ,r) d π ∪ Bow.arm (θ,r) d 0 =
        Bow.join (θ,r) d π 0 ∪ Bow.cap (θ,r) 0 0 := by
    unfold Bow.arm Bow.join
    ext
    simp only [mem_union]
    tauto
  constructor
  · refine plan (s := π/2) (e := true) (Span.pole ((abs_of_pos h₀.1).trans_le hd.2)) hv ?_
    intro r hr
    obtain ⟨ho,hp,hs,hg,_⟩ := three ⟨ht,h₀,hr⟩ hw hd.1
    rw [hi]
    refine ⟨hw,hr,hv,ho,ho.union hp,hg,subset_union_left,hs,
      fitting ht hr ?_,fitting ht hr ?_⟩
    · intro z _
      simp only [Bow.join,mem_union,cap_test,model,ite_true,ha,hb]
    intro z hz
    rw [mem_union,or_iff_left_iff_imp.mpr (middle_cap hw h₀.1 hd.2 hz)]
    simp only [Bow.join,mem_union,cap_test,model,ite_true,ha,hb]
  refine plan (s := π/2) (e := true)
    (Span.pole (show |(0:ℝ)| ≤ w by rw [abs_zero]; exact hw.1.le)) hv ?_
  intro r hr
  obtain ⟨ho,hp,hs,_,hg⟩ := three ⟨ht,h₀,hr⟩ hw hd.1
  refine ⟨hw,hr,hv,hp.inter ho,hp,hg,inter_subset_left,subset_union_right.trans hs,
    fitting ht hr ?_,fitting ht hr ?_⟩
  · intro z hz
    rw [mem_inter_iff,and_iff_left_of_imp (middle_cap hw h₀.1 hd.2 hz)]
    simp only [cap_test,model,ite_true,Tip.altitude,sin_zero,zero_mul,or_self]
  intro z _
  simp only [cap_test,model,ite_true,Tip.altitude,sin_zero,zero_mul,or_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
