module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
import Mathlib.Tactic.Linarith

/-! # Restore the two ends of a clipped contact -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open scoped Topology

open Step.Jump
variable {S : Finset Sweep.Site → ℝ} {M r v w d : ℝ}

private theorem reverse (hs : StripEntropy S M) (r v w d : ℝ) :
    firstCost S r v w d = drop S r v w d := by
  have hq : Front.Rigid (fun z => -z) := ⟨0,-1,fun z => by simp [rotation_apply]⟩
  refine Flat.Force.rigid_charge hs.translate hq (window_first ..)
    ((window_D ..).union (window_left ..)) (window_back ..)
    (window_last ..) ((window_D ..).union (window_right ..)) (window_front ..)
    (.of_forall fun z => ?_) (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  all_goals
    simp only [first,last,left,right,front,back,D,mem_union,mem_inter_iff,
      Set.mem_sdiff,mem_tube,mem_ofPred_eq,Complex.neg_re,Complex.neg_im,chord,neg_sq,abs_neg]
    grind

variable {X Y : Set ℂ}

private theorem grow (hs : Submodular S) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : Sweep.Window X) (hY : Sweep.Window Y)
    (huf : X ⊆ front r v) (hub : Y ⊆ back r w) :
    charge S X (D r) Y ≤ contact S r (v*r) (w*r) := by
  have ha := apart_wings hr hv hw
  refine (Step.Apron.enlarge hs hX (window_front ..) (window_D _) hY huf
    (ha.mono_right hub)).trans ?_
  change _ ≤ charge S (front r v) _ (back r w)
  rw [charge_symm,charge_symm S (front r v)]
  exact Step.Apron.enlarge hs hY (window_back ..) (window_D _) (window_front ..) hub ha.symm

theorem clip_le (hs : StripEntropy S M) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (d : ℝ) :
    0 ≤ contact S r (v*r) (w*r) - clipped S r v w d ∧
    contact S r (v*r) (w*r) - clipped S r v w d ≤ drop S r v w d + drop S r w v d := by
  rw [Arm.Slot.contact_split,reverse hs]
  refine ⟨add_nonneg (Arm.Slot.first_nonneg hs.submod hr hv hw |>.trans_eq (reverse hs ..))
    (Arm.Slot.last_nonneg hs.submod hr hv hw),add_le_add le_rfl ?_⟩
  rw [lastCost,drop,charge_symm S (last r w d) _ (front r v)]
  exact Step.Apron.enlarge hs.submod (window_left r v d) (window_front r v)
    ((window_D r).union (window_right r w d)) (window_last r w d) inter_subset_left
    ((apart_wings hr hv hw).mono_right sdiff_subset)

theorem clip_le_of_subset (hs : StripEntropy S M) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (d : ℝ) (hX : Sweep.Window X) (hY : Sweep.Window Y)
    (hlu : left r v d ⊆ X) (hru : right r w d ⊆ Y)
    (huf : X ⊆ front r v) (hub : Y ⊆ back r w) :
    0 ≤ contact S r (v*r) (w*r) - charge S X (D r) Y ∧
    contact S r (v*r) (w*r) - charge S X (D r) Y ≤ drop S r v w d + drop S r w v d := by
  refine ⟨sub_nonneg.mpr (grow hs.submod hr hv hw hX hY huf hub),?_⟩
  refine (sub_le_sub_left ?_ _).trans (clip_le hs hr hv hw d).2
  have hxy := (apart_wings hr hv hw).mono huf hub
  unfold clipped
  refine (Step.Apron.enlarge hs.submod (window_left ..) hX (window_D r)
    (window_right ..) hlu (hxy.mono_right hru)).trans ?_
  rw [charge_symm,charge_symm S X (D r) Y]
  exact Step.Apron.enlarge hs.submod (window_right ..) hY (window_D r) hX hru hxy.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
