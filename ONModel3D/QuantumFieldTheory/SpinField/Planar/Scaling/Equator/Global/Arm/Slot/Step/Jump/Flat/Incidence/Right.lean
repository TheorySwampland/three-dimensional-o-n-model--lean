module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Definition
import Mathlib.Tactic.Linarith

/-! Shorten the lower arm and retain a vertical strip inside it.
The resulting lower cost has the previously estimated right-angle
geometry. The rate change is paid only at the short width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

theorem vertical (S : Finset Sweep.Site → ℝ) (T H A : ℝ) :
    F S T H 0 A (fun _ => 0) = Force.F S T H A := by
  have hd (z : ℂ) : z + Complex.mk (-A) 0 ∈ D T 0 A ↔ z ∈ Force.D T := by
    simp only [D,Force.D,mem_ofPred_eq,Complex.add_re,Complex.add_im,add_zero,zero_mul,sub_zero,
      lt_add_iff_pos_left]
    tauto
  have hu (z : ℂ) : z + Complex.mk (-A) 0 ∈ U H (fun _ => 0) ↔ z ∈ Force.Z H A := by
    simp only [U,Force.Z,mem_ofPred_eq,Complex.add_re,Complex.add_im,add_zero,← sub_eq_add_neg,
      sub_pos]
    tauto
  unfold F Force.F
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : Complex.mk (-A - 0*y) y = Complex.mk 0 y + Complex.mk (-A) 0 := by
    apply Complex.ext <;> simp
  simp only [pBase,pNeg]
  rw [he,inside_translate S _ hd]
  apply congrArg (_ - ·)
  exact inside_translate S _ (fun w => or_congr (hd w) (hu w)) _

theorem subset_at_seam (ha : 0 < A) (hT : A ≤ T) (hm : m ≤ 1/4) :
    D A 0 (A/4) ⊆ D T m A := by
  rintro z ⟨hl,hu,hz⟩
  refine ⟨lt_of_le_of_lt (neg_le_neg hT) hl,hu,lt_of_le_of_lt ?_ hz⟩
  have hm' := mul_le_mul_of_nonpos_right hm hu.le
  linarith only [hm',hl,ha]

theorem F_le_force (hs : StripEntropy S b) (he : stripRate S T ≤ stripCeiling S)
    (ha : 0 < A) (hT : A ≤ T) (hH : 0 < H) (hf : Profile H f) (hm : m ≤ 1/4)
    (hp : ∀ y ∈ Ioo 0 H, 0 ≤ f y) :
    F S T H m A f ≤ stripGap S A + Force.F S A H (A/4) := by
  have hit := ha.trans_le hT
  have h₀ := Profile.const H 0
  refine (mono_upper hs hf.1 h₀.1 hp).trans ?_
  rw [← vertical,F_eq hs hit hH h₀,F_eq hs ha hH h₀,stripGap]
  have hi :
      (∫ y in Ioo 0 H, pPos S T H m A (fun _ => 0) y) ≤
      ∫ y in Ioo 0 H, pPos S A H 0 (A/4) (fun _ => 0) y := by
    refine integral_mono (integrable_pPos hs.site T H m A h₀.1 0 H)
      (integrable_pPos hs.site A H 0 (A/4) h₀.1 0 H) fun _ => ?_
    exact inside_antitone hs.submod hs.site (measurable_J _ _ _ _ h₀.1)
      (measurable_J _ _ _ _ h₀.1)
      (Set.union_subset_union (subset_at_seam ha hT hm) (Set.Subset.refl _)) _
  have hr := hs.monotone (mem_Ioi.mpr (add_pos ha hH)) (mem_Ioi.mpr (add_pos hit hH))
    (add_le_add hT le_rfl)
  linarith only [he,hi,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
