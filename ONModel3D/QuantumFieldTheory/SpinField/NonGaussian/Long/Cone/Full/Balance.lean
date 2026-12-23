module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Family

/-! The inequality of one arrival state, summed over all centres and divided by the row. The last term is the row carried by the normalised deficits, and the total weight of the deficits is read between short legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {S : Arrival} {l a m : ℝ}
  {ω κ ζ κ' : Space → ℝ} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

/-- The cubic polynomial of the clock, read at the terminal window. -/
def lowerRead (R : List (Space → ℝ) → (Space → ℝ) → ℝ) (l : ℝ) (ω ζ : Space → ℝ) : ℝ :=
  R [] ω - (2+2*l)*R [ζ] ω + (1+4*l)*R [ζ,ζ] ω - 2*l*R [ζ,ζ,ζ] ω

/-- One mark with an exponentially small constant and a square, read at the short leg window. -/
def upperRead (R : List (Space → ℝ) → (Space → ℝ) → ℝ) (l : ℝ) (ω κ ζ : Space → ℝ) : ℝ :=
  (Real.exp (-(l/2))+4)*R [ω] κ - 8*R [ω,ζ] κ + 4*R [ω,ζ,ζ] κ

theorem lowerRead_div (l : ℝ) (ω ζ : Space → ℝ) :
    lowerRead (reading S ν n) l ω ζ = lowerRead (gather S ν n) l ω ζ / S.row n := by
  simp only [lowerRead,reading_eq]
  ring

theorem upperRead_div (l : ℝ) (ω κ ζ : Space → ℝ) :
    upperRead (reading S ν n) l ω κ ζ = upperRead (gather S ν n) l ω κ ζ / S.row n := by
  simp only [upperRead,reading_eq]
  ring

theorem unit_height (n : ℕ) (hm : m ≠ 0) :
    4*(a*(((2:ℝ)^n)^3 * axial ν (2^n)))*unit ν n = 4*a/m * height ν n m := by
  rw [unit,height]
  field_simp

theorem balance (h : Capped ν n κ' a m) (ha : 0 ≤ a) (hm : 0 < m) (hP : Placed S ν n l ζ T c)
    (hc : Covers ω κ κ') (hω : ∀ x, 0 ≤ ω x) (hκ : ∀ x, 0 ≤ κ x) (hg : ∀ i ∈ T, 0 ≤ g i)
    (h₀ : 0 ≤ S.q) (hq : S.q ≤ 1) (hr : 0 < S.row n) :
    ∑ i ∈ T, g i * lowerRead (reading S ν n) l (shift (c i) ω) (shift (c i) ζ) ≤
      4*a/m * ∑ i ∈ T, g i * upperRead (reading S ν n) l (shift (c i) ω) (shift (c i) κ) (shift (c i) ζ) +
        (∑ x, burden S ν n l m ω κ ζ T c g x * response S.graph S.q S.a x) / S.row n := by
  have hH := height_pos h.free n hm
  have hs (i : Site) (hi : i ∈ T) := (hP.loops i hi).step (κ := shift (c i) κ) (ω := shift (c i) ω)
    (f := a*(((2:ℝ)^n)^3 * axial ν (2^n))) (M := height ν n m) (fun _ => hκ _) (fun _ => hω _)
    (mul_nonneg ha (mul_nonneg (by positivity) (axial_pos h.free _).le)) hH.le
    (fun x hx => h.pairs (p := c i) hc hκ h₀ hq x hx) (fun x hx => h.legs (p := c i) hc hq x hx)
  let D (i : Site) := ∑ x : ↥S.box, shift (c i) ω (place n S.o x.val) *
    deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x * response S.graph S.q S.a x
  have ht := Finset.sum_le_sum fun i (hi : i ∈ T) => mul_le_mul_of_nonneg_left (hs i hi) (hg i hi)
  have hb : ∑ x, burden S ν n l m ω κ ζ T c g x * response S.graph S.q S.a x =
      (∑ i ∈ T, g i * D i) / height ν n m := by
    simp only [burden,D,div_mul_eq_mul_div,Finset.sum_mul,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring)
  rw [hb]
  simp only [lowerRead_div,upperRead_div,mul_div_assoc']
  rw [← Finset.sum_div,← Finset.sum_div,mul_div_assoc',← add_div]
  refine div_le_div_of_nonneg_right ?_ hr.le
  refine le_of_mul_le_mul_left ?_ hH
  have e₁ : height ν n m * ∑ i ∈ T, g i * lowerRead (gather S ν n) l (shift (c i) ω) (shift (c i) ζ) =
      ∑ i ∈ T, g i * (height ν n m * lowerRead (gather S ν n) l (shift (c i) ω) (shift (c i) ζ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have e₂ : height ν n m * (4*a/m * (∑ i ∈ T, g i * upperRead (gather S ν n) l (shift (c i) ω)
      (shift (c i) κ) (shift (c i) ζ)) + (∑ i ∈ T, g i * D i) / height ν n m) =
        ∑ i ∈ T, g i * (4*a/m * height ν n m * upperRead (gather S ν n) l (shift (c i) ω)
          (shift (c i) κ) (shift (c i) ζ) + D i) := by
    rw [mul_add,mul_div_cancel₀ _ hH.ne']
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [e₁,e₂,← unit_height n hm.ne']
  exact ht

/-- The total weight of the deficits in units of the volume. -/
theorem burden_sum (h : Capped ν n κ' a m) (hm : 0 < m) (hP : Placed S ν n l ζ T c)
    (hω : ∀ x, 0 ≤ ω x) (hκ : ∀ x, 0 ≤ κ x) (hg : ∀ i ∈ T, 0 ≤ g i) :
    ∑ x, burden S ν n l m ω κ ζ T c g x ≤ (∑ i ∈ T, g i *
      ((∑ x : ↥S.box, shift (c i) ω (place n S.o x.val)) / ((2:ℝ)^n)^3 -
        2/m * (between S ν n [shift (c i) ω] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^n)^6 * axial ν (2^n)) -
          2*l*(between S ν n [shift (c i) ω,shift (c i) ζ] (shift (c i) κ) (shift (c i) κ) /
            (((2:ℝ)^n)^6 * axial ν (2^n)))))) * ((2:ℝ)^n)^3 := by
  have hH := height_pos h.free n hm
  have hA := axial_pos h.free (2^n)
  have hB := Qualification.amplitude_pos h.free (2^n)
  have he : ∑ x, burden S ν n l m ω κ ζ T c g x = (∑ i ∈ T, g i * ∑ x : ↥S.box,
      shift (c i) ω (place n S.o x.val) *
        deficit S ν n l (height ν n m) (shift (c i) κ) (shift (c i) ζ) x) / height ν n m := by
    simp only [burden,Finset.mul_sum]
    rw [← Finset.sum_div,Finset.sum_comm]
  rw [he,div_le_iff₀ hH,mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hP.loops i hi).average (κ := shift (c i) κ) (ω := shift (c i) ω)
    (fun _ => hκ _) (fun _ => hω _) _).trans_eq ?_) (hg i hi)
  rw [unit,height]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
