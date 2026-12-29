module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Balance
import Mathlib.Tactic.Linarith

/-! The signed lower loss equals a difference of strip rates plus the
remaining upper flux. Thus its dependence on the lower slope and
offset can be compared without moving the observed root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

theorem F_eq (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (hf : Profile H f) (m A : ℝ) :
    F S T H m A f = stripRate S T - stripRate S (T+H) +
      ∫ y in Ioo 0 H, pPos S T H m A f y := by
  rw [F,integral_sub (integrable_pBase hs.site T m A (-T) 0)
    (integrable_pNeg hs.site T H m A hf.1 (-T) 0),base hs hT,← balance hs hT hH hf m A]
  ring

variable {m' A' : ℝ} {g : ℝ → ℝ}

theorem lower_subset (T : ℝ) (hm : m ≤ m') (ha : A' ≤ A) : D T m' A' ⊆ D T m A := by
  rintro z ⟨hl,hu,hz⟩
  exact ⟨hl,hu,lt_of_le_of_lt (sub_le_sub (neg_le_neg ha)
    (mul_le_mul_of_nonpos_right hm hu.le)) hz⟩

theorem mono_lower (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H) (hf : Profile H f)
    (hm : m ≤ m') (ha : A' ≤ A) :
    F S T H m A f ≤ F S T H m' A' f := by
  rw [F_eq hs hT hH hf,F_eq hs hT hH hf]
  refine add_le_add le_rfl (integral_mono (integrable_pPos hs.site T H m A hf.1 0 H)
    (integrable_pPos hs.site T H m' A' hf.1 0 H) fun _ => ?_)
  exact inside_antitone hs.submod hs.site (measurable_J _ _ _ _ hf.1)
    (measurable_J _ _ _ _ hf.1) (Set.union_subset_union (lower_subset T hm ha) (Set.Subset.refl _)) _

theorem mono_upper (hs : StripEntropy S b) (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ y ∈ Ioo 0 H, g y ≤ f y) :
    F S T H m A f ≤ F S T H m A g := by
  have hu : U H f ⊆ U H g := fun _ h =>
    ⟨h.1,h.2.1,lt_of_le_of_lt (hfg _ ⟨h.1,h.2.1⟩) h.2.2⟩
  have hi := integrable_pBase hs.site T m A (-T) 0
  refine integral_mono (hi.sub (integrable_pNeg hs.site T H m A hf (-T) 0))
    (hi.sub (integrable_pNeg hs.site T H m A hg (-T) 0)) fun _ => ?_
  exact sub_le_sub_left (inside_antitone hs.submod hs.site (measurable_J _ _ _ _ hf)
    (measurable_J _ _ _ _ hg) (Set.union_subset_union (Set.Subset.refl _) hu) _) _

theorem mono (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (hf : Profile H f) (hg : Profile H g) (hm : m ≤ m') (ha : A' ≤ A)
    (hfg : ∀ y ∈ Ioo 0 H, g y ≤ f y) :
    F S T H m A f ≤ F S T H m' A' g :=
  (mono_lower hs hT hH hf hm ha).trans (mono_upper hs hf.1 hg.1 hfg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
