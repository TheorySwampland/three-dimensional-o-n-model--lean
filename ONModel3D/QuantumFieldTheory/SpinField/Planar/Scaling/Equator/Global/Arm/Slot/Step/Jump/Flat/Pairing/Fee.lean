module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
import Mathlib.Tactic.Linarith

/-! # Costs in an asymmetric rectangle

The two widths and the depth will be exhausted independently. Throughout
the exhaustion the test occupies the same fixed band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M : ℝ}

def lower (l r H : ℝ) := {z : ℂ | -l < z.re ∧ z.re < r ∧ -H < z.im ∧ z.im < 0}

def upper (l r H : ℝ) := {z : ℂ | -l < z.re ∧ z.re < r ∧ 0 ≤ z.im ∧ z.im < H}

def south (S : Finset Sweep.Site → ℝ) (R e l r H : ℝ) :=
  average S (bar R e ∪ lower l r H) - average S (lower l r H)

def north (S : Finset Sweep.Site → ℝ) (R e l r H : ℝ) :=
  average S (bar R e ∪ (upper l r H \ bar R e)) - average S (upper l r H \ bar R e)

theorem window_lower (l r H : ℝ) : Sweep.Window (lower l r H) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
        (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room (max l r) H).bounded.subset ?_
  rintro z ⟨hl,hr,hh,hm⟩
  exact ⟨abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (le_max_left ..)) hl,
    hr.trans_le (le_max_right ..)⟩,abs_lt.mpr ⟨hh,by linarith only [hh,hm]⟩⟩

theorem window_upper (l r H : ℝ) : Sweep.Window (upper l r H) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
        (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room (max l r) H).bounded.subset ?_
  rintro z ⟨hl,hr,hm,hh⟩
  exact ⟨abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (le_max_left ..)) hl,
    hr.trans_le (le_max_right ..)⟩,by rwa [abs_of_nonneg hm]⟩

theorem lower_same (W H : ℝ) : lower W W H = bottom W H := by
  ext z
  simp only [lower,bottom,room,mem_ofPred_eq,mem_inter_iff,abs_lt]
  constructor
  · rintro ⟨hl,hr,hh,hm⟩
    exact ⟨⟨⟨hl,hr⟩,hh,by linarith only [hh,hm]⟩,hm⟩
  rintro ⟨⟨⟨hl,hr⟩,hh,_⟩,hm⟩
  exact ⟨hl,hr,hh,hm⟩

theorem upper_same (W H : ℝ) : upper W W H = top W H := by
  ext z
  simp only [upper,top,room,mem_ofPred_eq,mem_inter_iff,abs_lt]
  constructor
  · rintro ⟨hl,hr,hm,hh⟩
    exact ⟨⟨⟨hl,hr⟩,by linarith only [hh,hm],hh⟩,hm⟩
  rintro ⟨⟨⟨hl,hr⟩,_,hh⟩,hm⟩
  exact ⟨hl,hr,hm,hh⟩

theorem one_eq (S : Finset Sweep.Site → ℝ) (W H R e : ℝ) :
    one S W H R e = south S R e W W H + north S R e W W H := by
  rw [south,north,lower_same,upper_same]
  rfl

theorem disjoint_lower (R e l r H : ℝ) : Disjoint (bar R e) (lower l r H) :=
  disjoint_left.mpr fun _ hx hd => hx.2.1.not_gt hd.2.2.2

theorem south_mono (hs : Submodular S) {l' r' H' : ℝ}
    (hl : l ≤ l') (hr : r ≤ r') (hh : H ≤ H') (R e : ℝ) :
    south S R e l' r' H' ≤ south S R e l r H := by
  apply Buffer.forward hs (window_bar ..) (window_lower ..) (window_lower ..) _ (disjoint_lower ..)
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨lt_of_le_of_lt (neg_le_neg hl) h₁,h₂.trans_le hr,
    lt_of_le_of_lt (neg_le_neg hh) h₃,h₄⟩

theorem north_mono (hs : Submodular S) {l' r' H' : ℝ}
    (hl : l ≤ l') (hr : r ≤ r') (hh : H ≤ H') (R e : ℝ) :
    north S R e l' r' H' ≤ north S R e l r H := by
  refine Buffer.forward hs (window_bar ..) ((window_upper ..).sdiff (window_bar ..))
    ((window_upper ..).sdiff (window_bar ..)) ?_ (disjoint_left.mpr fun _ hx hd => hd.2 hx)
  rintro z ⟨⟨h₁,h₂,h₃,h₄⟩,hx⟩
  exact ⟨⟨lt_of_le_of_lt (neg_le_neg hl) h₁,h₂.trans_le hr,h₃,h₄.trans_le hh⟩,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
