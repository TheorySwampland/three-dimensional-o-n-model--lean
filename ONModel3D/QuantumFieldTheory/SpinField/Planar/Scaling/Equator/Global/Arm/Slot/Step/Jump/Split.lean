module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Frame
import Mathlib.Tactic.Linarith

/-! # A rectangular payment inside a shrinking region

At each split the larger rectangle replaces part of the test,
and the rest of the test is retained. The next upper buffer contains
the rectangle just used. All estimates are for ordinary entropy
increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {X Y U Z V G : Set ℂ} {F : Frame}

def residual (S : Finset Sweep.Site → ℝ) (X Z G : Set ℂ) :=
  price S X (Z \ (G ∪ X)) G

theorem inflate (hs : Submodular S) (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hu : Sweep.Window U) (hz : Sweep.Window Z) (hg : Sweep.Window G)
    (hxu : X ⊆ U) (huz : U ⊆ Z) (hd : Disjoint U G) :
    residual S X Z G ≤ residual S U Z G := by
  exact Step.compare hs he hx hu (hz.sdiff (hg.union hx)) hg (hz.sdiff (hg.union hu)) hg
    (by grind) (hd.mono_left hxu) (by grind) (by grind) hd hxu
    (by grind) (by grind) (Subset.refl _)

theorem clip (hs : Submodular S)
    (hy : Sweep.Window Y) (hz : Sweep.Window Z) (hv : Sweep.Window V) (hg : Sweep.Window G)
    (h : V ⊆ Z) (hd : Disjoint Y G) :
    residual S Y Z G ≤ residual S Y V (G ∩ V) := by
  exact add_le_add (forward hs hy (hv.sdiff ((hg.inter hv).union hy))
    (hz.sdiff (hg.union hy)) (by grind) (by grind))
    (forward hs hy (hg.inter hv) hg inter_subset_left hd)

theorem band_le (hs : Submodular S) (he : ExteriorMonotone S) (hf : Measurable F.graph)
    (hu : Sweep.Window U) (hz : Sweep.Window Z) (hg : Sweep.Window G)
    (hub : U ⊆ F.band) (hbz : F.band ⊆ Z) (hd : Disjoint U G)
    (hl : F.lower ⊆ Z) (ha : Disjoint F.lower G) (hk : F.upper ⊆ G) :
    residual S U Z G ≤ F.reading S := by
  have h₁ : Disjoint F.band F.upper := disjoint_left.mpr fun _ h h' => h'.2 h
  have h₂ : Disjoint F.band F.lower := disjoint_left.mpr fun _ h h' => h'.2 h
  exact Step.compare hs he hu (F.window_band hf) (hz.sdiff (hg.union hu)) hg
    (F.window_lower hf) (F.window_upper hf) (by grind) hd (by grind) h₂ h₁ hub
    (by grind) (by grind) hk

theorem descend (hs : Submodular S) (he : ExteriorMonotone S) (hf : Measurable F.graph)
    (hx : Sweep.Window X) (hy : Sweep.Window Y) (hu : Sweep.Window U)
    (hz : Sweep.Window Z) (hv : Sweep.Window V) (hg : Sweep.Window G)
    (hx' : X ⊆ Y ∪ U) (hy' : Y ⊆ Z) (hv' : V ⊆ Z) (hub : U ⊆ F.band) (hbz : F.band ⊆ Z)
    (hd : Disjoint (Y ∪ U) G) (ha : Disjoint Y U)
    (hl : F.lower ⊆ Z) (hk : Disjoint F.lower G) (ht : F.upper ⊆ G) :
    residual S X Z G ≤ F.reading S + residual S Y V ((G ∪ U) ∩ V) := by
  refine (inflate hs he hx (hy.union hu) hz hg hx'
    (union_subset hy' (hub.trans hbz)) hd).trans ?_
  have h₁ := clip hs hy hz hv (hg.union hu) hv'
    (disjoint_union_right.mpr ⟨hd.mono_left subset_union_left,ha⟩)
  have h₂ := band_le hs he hf hu hz hg hub hbz (hd.mono_left subset_union_right) hl hk ht
  rw [residual,Step.append,
    show Z \ (G ∪ (Y ∪ U)) = Z \ (G ∪ U ∪ Y) by grind,
    show Z \ (G ∪ U ∪ Y) ∪ Y = Z \ (G ∪ U) by grind,add_comm]
  exact add_le_add h₂ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
