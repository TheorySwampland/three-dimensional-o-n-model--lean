module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Thin

/-! One arrival state and finitely many centres. All windows are moved together to each centre. The caps for short legs hold at every centre, and the normalised deficits form one weight on the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Bridge.Prediction (region mem_region Shrink mem_observedSites)
open Bridge.Chain.Lattice (vertex)
open Harmonic (Limit.Joint)
open Relative.Probe (frame)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n M B : ℕ} {S : Arrival} {l J α : ℝ}
  {ω κ ζ κ' : Space → ℝ} {p : Space} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

/-- The common bound of the marked short pairs. -/
def height (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (m : ℝ) : ℝ :=
  m * (((2:ℝ)^n)^6 * axial ν (2^n) * Qualification.amplitude ν (2^n))

theorem height_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) {m : ℝ} (hm : 0 < m) : 0 < height ν n m :=
  mul_pos hm (mul_pos (mul_pos (by positivity) (axial_pos hν _)) (Qualification.amplitude_pos hν _))

/-- What the free state gives for the short legs at one scale. -/
structure Capped (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (κ' : Space → ℝ) (j m : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  window : Window κ' 8
  leg : ∑ z ∈ box (8*2^n), κ' (place n 0 z) * twoPoint ν z ≤ j * (((2:ℝ)^n)^3 * axial ν (2^n))
  pair : ∑ y ∈ box (8*2^n), ∑ z ∈ box (8*2^n), κ' (place n 0 y) * κ' (place n 0 z) * vertex ν y z 0 ≤
    height ν n m

/-- The short legs κ are covered by κ' when seen from any mark in ω. -/
def Covers (ω κ κ' : Space → ℝ) : Prop := ∀ u, ω u ≠ 0 → ∀ w, κ w ≤ κ' (w-u)

theorem Covers.at (h : Covers ω κ κ') (o x y : Site) (hx : shift p ω (place n o x) ≠ 0) :
    shift p κ (place n o y) ≤ κ' (place n 0 (y-x)) := by
  refine (h _ hx _).trans_eq (congrArg κ' ?_)
  rw [sub_sub_sub_cancel_right,place_shift n o,place_shift n o x,sub_eq_iff_eq_add,← place_add]
  congr 1
  abel

theorem Capped.legs (h : Capped ν n κ' α J) (hc : Covers ω κ κ') (hq : S.q ≤ 1) (x : ↥S.box)
    (hx : shift p ω (place n S.o x.val) ≠ 0) :
    ∑ b, shift p κ (place n S.o b.val) * response S.graph S.q b x ≤ α * (((2:ℝ)^n)^3 * axial ν (2^n)) :=
  (leg_bound (f := shift p κ) h.free hq h.window (L := 8) (by norm_num) S.o x fun y => hc.at S.o x.val y.val hx).trans h.leg

theorem Capped.pairs (h : Capped ν n κ' α J) (hc : Covers ω κ κ') (hκ : ∀ x, 0 ≤ κ x) (h₀ : 0 ≤ S.q)
    (hq : S.q ≤ 1) (x : ↥S.box) (hx : shift p ω (place n S.o x.val) ≠ 0) :
    ∑ b, ∑ c, shift p κ (place n S.o b.val) * shift p κ (place n S.o c.val) *
      pairResponse S.graph S.q b c x ≤ height ν n J :=
  (pair_bound (f := shift p κ) h.free h₀ hq (fun _ => hκ _) h.window (L := 8) (by norm_num) S.o x
    fun y => hc.at S.o x.val y.val hx).trans h.pair

/-- All loops have the required coefficient. -/
structure Placed (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (l : ℝ)
    (ζ : Space → ℝ) (T : Finset Site) (c : Site → Space) : Prop where
  loops : ∀ i ∈ T, Local S ν n l (shift (c i) ζ)

/-- The normalised deficits of all centres at one site. -/
def burden (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (l m : ℝ)
    (ω κ ζ : Space → ℝ) (T : Finset Site) (c : Site → Space) (g : Site → ℝ) (x : ↥S.box) : ℝ :=
  (∑ i ∈ T, g i * (shift (c i) ω (place n S.o x.val) *
    deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x)) / height ν n m

theorem burden_mem (h : Capped ν n κ' α J) (hJ : 0 < J) (hP : Placed S ν n l ζ T c) (hc : Covers ω κ κ')
    (hω : ∀ x, 0 ≤ ω x) (hκ : ∀ x, 0 ≤ κ x) (hg : ∀ i ∈ T, 0 ≤ g i) (h₀ : 0 ≤ S.q) (hq : S.q ≤ 1)
    (hs : ∀ x, ∑ i ∈ T, g i * shift (c i) ω x ≤ 1) (x : ↥S.box) :
    0 ≤ burden S ν n l J ω κ ζ T c g x ∧ burden S ν n l J ω κ ζ T c g x ≤ 1 := by
  have hH := height_pos h.free n hJ
  have hd (i : Site) (hi : i ∈ T) (hx : shift (c i) ω (place n S.o x.val) ≠ 0) :=
    (hP.loops i hi).deficit_mem (κ := shift (c i) κ) (fun _ => hκ _)
      (h.pairs (p := c i) hc hκ h₀ hq x hx)
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hg i hi) ?_) hH.le
    by_cases hx : shift (c i) ω (place n S.o x.val) = 0
    · rw [hx,zero_mul]
    · exact mul_nonneg (hω _) (hd i hi hx).1
  · rw [burden,div_le_one hH]
    calc
      _ ≤ ∑ i ∈ T, g i * shift (c i) ω (place n S.o x.val) * height ν n J := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hg i hi)
        by_cases hx : shift (c i) ω (place n S.o x.val) = 0
        · rw [hx,zero_mul,zero_mul]
        · exact mul_le_mul_of_nonneg_left (hd i hi hx).2 (hω _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left hH.le (hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
