module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition

/-! Use both horizontal openings for a test which can meet both sides
of a straight edge. This also estimates the last term when the
two buffers have expanded beyond the whole nonconstant profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Flat (room bar window_room window_bar)

variable {S : Finset Sweep.Site → ℝ} {P Q X Y A B : Set ℂ} {p : ℂ → ℂ}
    {r w d : ℝ}

theorem fee_congr (ht : TranslationInvariant S) (hr : Front.Rigid p)
    (hp : Sweep.Window P) (hq : Sweep.Window Q)
    (hx : Sweep.Window X) (hy : Sweep.Window Y)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ P ↔ p z ∈ Q)
    (k : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ X ↔ p z ∈ Y)
    (e : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ P → (z ∈ A ↔ p z ∈ B)) :
    fee S P X A = fee S Q Y B := by
  unfold fee
  refine congrArg₂ (· + ·)
    (gain_congr ht hr hx (inside hp ha) hy (inside hq hb) k ?_)
    (gain_congr ht hr hx (outside hp ha) hy (outside hq hb) k ?_)
  · filter_upwards [h,e] with z hz he
    exact and_congr_right_iff.mpr he |>.trans (and_congr_left_iff.mpr fun _ => hz)
  filter_upwards [h,e] with z hz he
  exact and_congr_right_iff.mpr (fun h' => not_congr (he h')) |>.trans
    (and_congr_left_iff.mpr fun _ => hz)

def south : Set ℂ := {z | z.im < 0}

theorem measurable_south : MeasurableSet south :=
  (isOpen_lt Complex.continuous_im continuous_const).measurableSet

theorem fee_bar (S : Finset Sweep.Site → ℝ) (r w d : ℝ) :
    fee S (room r r) (bar w d) south = Rim.G S r w d := by
  have hl : room r r ∩ south = Flat.bottom r r := rfl
  have hu : room r r \ south = Flat.top r r := by
    ext z
    simp [south,Flat.top]
  have hd : Flat.bottom r r \ bar w d = Flat.bottom r r :=
    by
      have hm : Disjoint (Flat.bottom r r) (bar w d) :=
        disjoint_left.mpr fun _ hz he => he.2.1.not_gt hz.2
      grind
  rw [fee_eq,hl,hu,hd]
  rfl

def negativeBar (w d : ℝ) := (fun z : ℂ => -z) ⁻¹' innerBar w d

theorem rigid_neg : Front.Rigid (fun z : ℂ => -z) := rigid_id.negative

theorem window_negative (w d : ℝ) : Sweep.Window (negativeBar w d) :=
  preimage_window rigid_neg (window_inner w d)

theorem fee_negative (ht : TranslationInvariant S) (r w d : ℝ) :
    fee S (room r r) (negativeBar w d) south = Rim.G S r w d := by
  rw [← fee_bar,fee_flip S _ _ south]
  refine fee_congr ht rigid_neg (window_room ..) (window_room ..)
    (window_negative ..) (window_bar ..) measurable_south.compl measurable_south
    (.of_forall (fun z => by simp [room])) ?_ ?_
  · filter_upwards [Front.avoid_im 0] with z hz
    change -z ∈ bar w d ∩ {u | 0 < u.im} ↔ -z ∈ bar w d
    refine and_iff_left_of_imp (fun h => lt_of_le_of_ne h.2.1 ?_)
    simpa only [Complex.neg_im,ne_eq,eq_neg_iff_add_eq_zero,zero_add] using hz
  filter_upwards [Front.avoid_im 0] with z hz
  intro _
  change (¬ z.im < 0) ↔ (-z).im < 0
  rw [Complex.neg_im,neg_lt_zero,not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hz),le_of_lt⟩

theorem pair (ht : TranslationInvariant S) (hw : w ≤ r) (hd : d ≤ r) :
    fee S (room r r) (box 0 w d) south = 2 * Rim.G S r w d := by
  have hp : bar w d ⊆ room r r := by
    rintro z ⟨hx,hy,h⟩
    exact ⟨hx.trans_le hw,by rw [abs_of_nonneg hy]; exact h.trans_le hd⟩
  have hn : negativeBar w d ⊆ room r r := by
    intro z hz
    simpa only [room,mem_ofPred_eq,Complex.neg_re,Complex.neg_im,abs_neg] using hp hz.1
  have nl : negativeBar w d ⊆ south := by
    intro z hz
    exact neg_pos.mp (show 0 < -z.im by simpa only [mem_ofPred_eq,Complex.neg_im] using hz.2)
  have hp' : Disjoint south (bar w d) :=
    disjoint_left.mpr fun _ h k => k.2.1.not_gt h
  have h : box 0 w d = negativeBar w d ∪ bar w d := by
    ext z
    simp only [box,negativeBar,innerBar,bar,mem_union,mem_inter_iff,mem_preimage,
      mem_ofPred_eq,Complex.zero_re,Complex.zero_im,Complex.neg_re,Complex.neg_im,
      sub_zero,abs_lt]
    grind
  rw [h,divide S hn hp (hp'.mono_left nl),show south \ bar w d = south by grind,union_eq_left.mpr nl,
    fee_bar,fee_negative ht,two_mul]

theorem pair_bound (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S)
    (hp : Sweep.Window P) (hx : Sweep.Window X) (ha : MeasurableSet A)
    (hw : w ≤ r) (hd : d ≤ r) (hqp : room r r ⊆ P) (hxy : X ⊆ box 0 w d)
    (h : ∀ z ∈ room r r, z ∉ box 0 w d → (z ∈ south ↔ z ∈ A)) :
    fee S P X A ≤ 2 * Rim.G S r w d := by
  rw [← pair ht hw hd]
  refine localize hs he hp (window_room ..) hx (window_box ..) ha measurable_south
    hqp hxy ?_ h
  intro z hz
  simp only [box,mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero] at hz
  exact ⟨hz.1.trans_le hw,hz.2.trans_le hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
