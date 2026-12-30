module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior

/-! Choosing the coarse mask everywhere recovers the splice of the
output law itself. All coefficients are independent of the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference Carrier
open Meet.Reading (project)
open scoped Classical

namespace Passage

variable {A X : Type} {V W I : Finset Site}

variable {F : Type} [Nonempty F]

theorem outlet (hw : W ⊆ V) (hi : I ⊆ W) :
    Shield.Test I W ∅
      (project (sdiff_subset : V \ I ⊆ V) ∘ (fun x : Trace.Pattern (F × A) V => Prod.snd ∘ x))
      (project (hi.trans hw) ∘ (fun x => Prod.snd ∘ x))
      (project (sdiff_subset_sdiff hw (Subset.refl I))) := by
  constructor
  · intro x y h
    funext j
    exact congrArg Prod.snd (h ⟨j.val,hw (hi j.property)⟩ j.property)
  · intro x y h j hj
    exact ⟨fun hj' => (notMem_empty _ hj').elim,fun _ => congrFun h ⟨j.val,hj⟩⟩
  · intro x y _ h
    funext j
    have he := congrArg Prod.snd (h ⟨j.val,hw (mem_sdiff.mp j.property).1⟩ j.property)
    exact he
  · intro x y h ht
    funext j
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp j.property
    by_cases hW : j.val ∈ W
    · exact congrFun h ⟨j.val,mem_sdiff.mpr ⟨hW,hj'⟩⟩
    exact congrArg Prod.snd (ht ⟨j.val,hj⟩ hW)

variable [Fintype F] [Fintype A] [MeasurableSpace F] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : Letters F} {z : Letters (F × A)} {q : Letters A}
    {K : F → UniqueCFT.Report.Law A} {d D : ℝ}

theorem splice_le (h : Trace.Link K p z q) (hq : Trace.Strict q) (hw : W ⊆ V)
    (hi : I ⊆ W) {e : ℝ} (hs : Shield.Bound (entries z V) I W e) :
    discrepancy q hw I ≤ e := by
  have he : Presents (entries z V) (fun x => Prod.snd ∘ x) q := h.second
  rw [← he.cost hq hw hi]
  exact hs ∅ _ _ _ (outlet hw hi)

theorem annular (hd : 0 < d) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ {F A : Type} [Nonempty F] [Fintype F] [Fintype A]
      [MeasurableSpace F] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters F} {z : Letters (F × A)} {q : Letters A}
      {K : F → UniqueCFT.Report.Law A},
      Trace.Link K p z q → Trace.Strict q → Shield.Annulus z d D → Annular q (d/2) C := by
  obtain ⟨B,hB,hb⟩ := power_decay 3 hd
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro F A _ _ _ _ _ _ p z q K h hq hs m n N hm hn hN
  have hw := Critical.Cut.box_subset hN
  have hi := Critical.Cut.box_subset (by omega : m ≤ n)
  have hu : Trace.window n 0 ⊆ box N := by rwa [Trace.window,Tier.move_zero]
  have he := hs hm hn hu
  rw [Trace.window,Trace.window,Tier.move_zero,Tier.move_zero] at he
  refine (splice_le h hq hw hi he).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (Nat.cast_nonneg _)) hD.le

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
