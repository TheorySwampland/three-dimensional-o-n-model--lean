module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Ready
import Mathlib.Tactic.Linarith

/-! Slice-wise control of just the negative part. Two contacts
may be close, in which case only this estimate is available before
the algebraic comparison with the other pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Filter Real Set MeasureTheory
open Latitude (widths belt)
open Loop (patch)

def Low (A : ℝ) (f : Bow.Field) := Bounds A fun z => min (f z) 0

variable {A B D : ℝ} {f g h : Bow.Field}

theorem Low.add_cost (ha : Low A f) (hb : Bounds B (fun z => g z-f z)) : Low (A+B) g := by
  intro θ ht
  obtain ⟨u,hu,hv,he⟩ := ha θ ht
  obtain ⟨v,hv',hu',he'⟩ := hb θ ht
  refine ⟨fun r => u r+v r,hu.add hv',?_,?_⟩
  · rw [integral_add hu hv']
    exact add_le_add hv hu'
  filter_upwards [he,he'] with r h₁ h₂
  have hi := (abs_le.mp h₁).1
  have hj := (abs_le.mp h₂).1
  rw [abs_of_nonpos (min_le_right ..),neg_le]
  exact le_min (by linarith only [hi,hj,min_le_left (f (θ,r)) (0:ℝ)])
    (by linarith only [hi,min_le_right (f (θ,r)) (0:ℝ),(abs_nonneg _).trans h₂])

theorem Low.recover (ha : Low A f) (hb : Low B g) (hd : Bounds D h)
    (he : ∀ z ∈ patch, f z + g z = h z) : Bounds (A+B+D) f := by
  intro θ ht
  obtain ⟨u,hu,hu',he₁⟩ := ha θ ht
  obtain ⟨v,hv,hv',he₂⟩ := hb θ ht
  obtain ⟨w,hw,hw',he₃⟩ := hd θ ht
  refine ⟨fun r => u r+v r+w r,(hu.add hv).add hw,?_,?_⟩
  · have huv : IntegrableOn (fun r => u r + v r) widths := hu.add hv
    rw [integral_add huv hw,integral_add hu hv]
    exact add_le_add (add_le_add hu' hv') hw'
  filter_upwards [he₁,he₂,he₃,ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)]
    with r h₁ h₂ h₃ hr
  have hi := he (θ,r) ⟨ht,hr⟩
  have hf := (abs_le.mp h₁).1.trans (min_le_left ..)
  have hg := (abs_le.mp h₂).1.trans (min_le_left ..)
  exact abs_le.mpr ⟨by linarith only [hf,(abs_nonneg _).trans h₂,(abs_nonneg _).trans h₃],
    by linarith only [hi,hg,(abs_nonneg _).trans h₁,(abs_le.mp h₃).2]⟩

theorem Low.weaken (h : Low A f) (he : A ≤ B) : Low B f :=
  Bounds.weaken h he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
