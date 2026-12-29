module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Position
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Separation of the control squares by lines. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set Filter
open scoped Topology

/-- One line has a family of closed squares on its left and another one on its right. -/
@[expose] def Parted {ι : Type*} (T : ι → Set ℂ) (I : Set ι) (k : ι) : Prop :=
  ∃ a b, (∀ i ∈ I, T i ⊆ side a b) ∧ T k ⊆ far a b

private theorem between {ι : Type*} {I : Set ι} (hI : I.Finite) {u : ι → ℝ} {v : ℝ}
    (h : ∀ i ∈ I, u i < v) : ∃ c, (∀ i ∈ I, u i < c) ∧ c < v := by
  have hu : ∀ᶠ c in 𝓝[<] v, ∀ i ∈ I, u i < c :=
    (eventually_all_finite hI).mpr fun i hi => mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (h i hi))
  have hv : ∀ᶠ c in 𝓝[<] v, c < v := self_mem_nhdsWithin
  exact (hu.and hv).exists

private def left : Circle := ⟨Complex.I,by simp [Submonoid.unitSphere]⟩

private theorem height_left (b w : ℂ) : height left b w = b.re - w.re := by
  rw [height_eq]
  simp [left]

private theorem height_right (b w : ℂ) : height left⁻¹ b w = w.re - b.re := by
  rw [height_eq,Circle.coe_inv_eq_conj]
  simp [left]

private theorem height_up (b w : ℂ) : height 1 b w = w.im - b.im := by
  rw [height_eq]
  simp

private theorem height_down (b w : ℂ) : height (-1) b w = b.im - w.im := by
  rw [height_eq]
  simp

/-- Squares placed before one square in a common direction lie across a line from it. -/
theorem parted_before {ι : Type*} {T : ι → Tile} {I : Set ι} (hI : I.Finite) {k : ι} {dir : Bool}
    (h : ∀ i ∈ I, (T i).Before dir (T k)) : Parted (fun i => closure (T i).large) I k := by
  have hm (P : Tile) {w : ℂ} (hw : w ∈ closure P.large) :=
    (mem_closure_square (mul_pos two_pos P.pos)).mp hw
  cases dir with
  | false =>
    obtain ⟨c,hu,hv⟩ := between hI (u := fun i => (T i).z.re + 2*(T i).d)
      (v := (T k).z.re - 2*(T k).d) h
    refine ⟨left,(c:ℂ),fun i hi w hw => ?_,fun w hw => ?_⟩
    · change 0 < height left c w
      rw [height_left,Complex.ofReal_re]
      linarith only [hu i hi,(abs_le.mp (hm _ hw).1).2]
    · change height left c w < 0
      rw [height_left,Complex.ofReal_re]
      linarith only [hv,(abs_le.mp (hm _ hw).1).1]
  | true =>
    obtain ⟨c,hu,hv⟩ := between hI (u := fun i => -((T i).z.im - 2*(T i).d))
      (v := -((T k).z.im + 2*(T k).d)) (fun i hi => by
        have hh := h i hi
        change (T k).z.im + 2*(T k).d < (T i).z.im - 2*(T i).d at hh
        linarith only [hh])
    refine ⟨1,⟨0,-c⟩,fun i hi w hw => ?_,fun w hw => ?_⟩
    · change 0 < height 1 _ w
      rw [height_up]
      linarith only [hu i hi,(abs_le.mp (hm _ hw).2).1]
    · change height 1 _ w < 0
      rw [height_up]
      linarith only [hv,(abs_le.mp (hm _ hw).2).2]

/-- The reverse order also gives a separating line. -/
theorem parted_after {ι : Type*} {T : ι → Tile} {I : Set ι} (hI : I.Finite) {k : ι} {dir : Bool}
    (h : ∀ i ∈ I, (T k).Before dir (T i)) : Parted (fun i => closure (T i).large) I k := by
  have hm (P : Tile) {w : ℂ} (hw : w ∈ closure P.large) :=
    (mem_closure_square (mul_pos two_pos P.pos)).mp hw
  cases dir with
  | false =>
    obtain ⟨c,hu,hv⟩ := between hI (u := fun i => -((T i).z.re - 2*(T i).d))
      (v := -((T k).z.re + 2*(T k).d)) (fun i hi => by
        have hh := h i hi
        change (T k).z.re + 2*(T k).d < (T i).z.re - 2*(T i).d at hh
        linarith only [hh])
    refine ⟨left⁻¹,((-c:ℝ):ℂ),fun i hi w hw => ?_,fun w hw => ?_⟩
    · change 0 < height left⁻¹ _ w
      rw [height_right,Complex.ofReal_re]
      linarith only [hu i hi,(abs_le.mp (hm _ hw).1).1]
    · change height left⁻¹ _ w < 0
      rw [height_right,Complex.ofReal_re]
      linarith only [hv,(abs_le.mp (hm _ hw).1).2]
  | true =>
    obtain ⟨c,hu,hv⟩ := between hI (u := fun i => (T i).z.im + 2*(T i).d)
      (v := (T k).z.im - 2*(T k).d) h
    refine ⟨-1,⟨0,c⟩,fun i hi w hw => ?_,fun w hw => ?_⟩
    · change 0 < height (-1) _ w
      rw [height_down]
      linarith only [hu i hi,(abs_le.mp (hm _ hw).2).2]
    · change height (-1) _ w < 0
      rw [height_down]
      linarith only [hv,(abs_le.mp (hm _ hw).2).1]

/-- Every group of the four original squares is separated from each remaining square. -/
theorem big_parted (r : ℝ) (hr : 0 < r) {I : Set (Fin 4)} {k : Fin 4} (hk : k ∉ I) :
    Parted (fun i => closure (big r hr i).large) I k := by
  obtain ⟨dir,h | h⟩ := big_single r hr k
  · exact parted_after (toFinite I) fun i hi => h i fun he => hk (he ▸ hi)
  · exact parted_before (toFinite I) fun i hi => h i fun he => hk (he ▸ hi)

/-- The selected pair of the five squares is separated from each remaining square. -/
theorem cut_parted (r : ℝ) (hr : 0 < r) {P Q : Tile}
    (hP : closure P.large ⊆ Contact.openSquare 0 (2*r))
    (hQ : closure Q.large ⊆ Contact.openSquare 0 (2*r)) {high : Bool} (hPQ : P.Before high Q)
    {k : Fin 5} (hk : k ∉ splitPair high) :
    Parted (fun i => closure (cut r hr P Q i).large) (splitPair high) k := by
  obtain ⟨dir,h | h⟩ := cut_split r hr hP hQ hPQ k hk
  · exact parted_before (toFinite _) h
  · exact parted_after (toFinite _) h

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
