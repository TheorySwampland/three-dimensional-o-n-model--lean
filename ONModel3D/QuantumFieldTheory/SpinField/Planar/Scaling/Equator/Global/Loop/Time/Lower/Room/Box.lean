module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Finite
public import UniqueCFT.Entropy.Contact.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight

/-! The original rectangular price bounds two arbitrary probes in one finite frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump
open scoped Pointwise

variable {W H w h N : ℝ}

theorem bar_top (hw : w ≤ W) (hh : h ≤ H) : Flat.bar w h ⊆ Flat.top W H := by
  rintro z ⟨hx,h₀,hy⟩
  exact ⟨⟨hx.trans_le hw,by rw [abs_of_nonneg h₀]; exact hy.trans_le hh⟩, h₀⟩

theorem below_top (W H : ℝ) : Disjoint (Flat.bottom W H) (Flat.top W H) :=
  Set.disjoint_left.mpr fun z hz ht => (show 0 ≤ z.im from ht.2).not_gt hz.2

theorem bar (hp : 0 < N) (w h : ℝ) :
    magnify N (Flat.bar w h) = Flat.bar (N*w) (N*h) := by
  ext z
  obtain ⟨x,rfl⟩ := (MulAction.surjective₀ hp.ne' : Function.Surjective (N • · : ℂ → ℂ)) z
  rw [show magnify N (Flat.bar w h) = N • Flat.bar w h from rfl,
    smul_mem_smul_set_iff₀ hp.ne']
  simp only [Flat.bar,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    abs_mul,abs_of_pos hp,mul_lt_mul_iff_right₀ hp,mul_nonneg_iff_of_pos_left hp]

theorem top (hp : 0 < N) (W H : ℝ) :
    magnify N (Flat.top W H) = Flat.top (N*W) (N*H) := by
  ext z
  obtain ⟨x,rfl⟩ := (MulAction.surjective₀ hp.ne' : Function.Surjective (N • · : ℂ → ℂ)) z
  rw [show magnify N (Flat.top W H) = N • Flat.top W H from rfl,
    smul_mem_smul_set_iff₀ hp.ne']
  simp only [Flat.top,Flat.room,mem_inter_iff,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,abs_mul,abs_of_pos hp,mul_lt_mul_iff_right₀ hp,mul_nonneg_iff_of_pos_left hp]

theorem bottom (hp : 0 < N) (W H : ℝ) :
    magnify N (Flat.bottom W H) = Flat.bottom (N*W) (N*H) := by
  ext z
  obtain ⟨x,rfl⟩ := (MulAction.surjective₀ hp.ne' : Function.Surjective (N • · : ℂ → ℂ)) z
  rw [show magnify N (Flat.bottom W H) = N • Flat.bottom W H from rfl,
    smul_mem_smul_set_iff₀ hp.ne']
  simp only [Flat.bottom,Flat.room,mem_inter_iff,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,abs_mul,abs_of_pos hp,mul_lt_mul_iff_right₀ hp,show ∀ y : ℝ, N*y < 0 ↔ y < 0 from fun y => by rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hp]]

theorem read_le {X B : Set ℂ} (hw : w ≤ W) (hh : h ≤ H) (ω : Circle × ℂ)
    (hB : Sweep.Window B) (hx : X ⊆ Flat.bar w h) (hd : Disjoint B (Flat.top W H))
    {n : ℕ} (ha : sites ω (Flat.bar w h) ⊆ Plane.layer n)
    (hc : sites ω (Flat.bottom W H) ⊆ Plane.layer n)
    (hg : sites ω (Flat.top W H \ Flat.bar w h) ⊆ Plane.layer n)
    (hb : sites ω B ⊆ Plane.layer n) :
    Light.reading (Plane.record n ∅) (sites ω X) (sites ω (Flat.bottom W H)) (sites ω B) ≤
      Arm.Opening.Finite.fee (Plane.record n ∅) (sites ω (Flat.bar w h))
        (sites ω (Flat.bottom W H)) (sites ω (Flat.top W H \ Flat.bar w h)) := by
  have he : sites ω (Flat.bar w h) ∪ sites ω (Flat.top W H \ Flat.bar w h) ⊆
      sites ω (Flat.top W H) :=
    Finset.union_subset (sites_mono (Flat.window_top ..).bounded (bar_top hw hh) _)
      (sites_mono (Flat.window_top ..).bounded sdiff_subset _)
  refine reading_fee ha hg hc hb (sites_mono (Flat.window_bar ..).bounded hx ω)
    (sites_disjoint (Flat.window_bar ..) ((Flat.window_top ..).sdiff (Flat.window_bar ..))
      disjoint_sdiff_self_right ω) ?_ ?_
  · exact (sites_disjoint (Flat.window_bottom ..) (Flat.window_top ..) (below_top W H) ω).mono_right he
  · exact (sites_disjoint hB (Flat.window_top ..) hd ω).mono_right he

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
