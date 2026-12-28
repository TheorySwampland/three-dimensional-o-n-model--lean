module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Crossing
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Quantitative spatial cutoff. The loss at the boundary is
absorbed by half the stopping level once the ratio of the radii
is large enough, depending only on the enlargement factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram

namespace Choose

def width (L : ℕ) : ℕ := 1024000 * (L+1)^4

variable {s t n L : ℕ}

theorem limit_pos (hs : 1 ≤ s) (hn : 1 ≤ n) (t : ℕ) : 0 < limit s t n := by
  have h : 0 < ((box t).card:ℝ) := by rw [Pressure.box_card]; positivity
  unfold limit
  positivity

theorem edge (hs : 1 ≤ s) (hn : 1 ≤ n) (hw : width L * t ≤ s) :
    (box (2*s)).card * (16 * (↑(L*t+t : ℕ):ℝ)^4) ≤ limit s t n / 2 := by
  have h₀ : ((box (2*s)).card:ℝ) ≤ 125 * (s:ℝ)^3 := by
    have h := StatisticalMechanics.Stiffness.Compact.box_card_le 2 hs
    norm_num at h
    exact h
  have h₁ : (t:ℝ)^3 ≤ (box t).card := by exact_mod_cast cube_le_card_box t
  have h₂ : 1024000 * ((L:ℝ)+1)^4 * t ≤ s := by
    simpa only [width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le.mpr hw : ((width L * t:ℕ):ℝ) ≤ s)
  unfold limit
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
  push_cast
  calc
    _ = 1024000 * ((L:ℝ)+1)^4 * t * ((t:ℝ)^3*(s:ℝ)^3 / 512) := by ring
    _ ≤ (s:ℝ) * ((t:ℝ)^3*(s:ℝ)^3 / 512) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = (t:ℝ)^3 * ((s:ℝ)/4)^4 / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hn))) zero_le_two

variable {I : Type} (p : I → Site)

def admitted (s t n L : ℕ) (w : List (Option I)) :=
  picked (box (2*s)) (weight s) (fun z => target p z (L*t)) (limit s t n) w

def successful (s t n L : ℕ) (w : List (Option I)) :=
  useful (box (2*s)) (weight s) (fun z => target p z (L*t)) (limit s t n)
    (fun z => target p z t) w

theorem admitted_le (hs : 1 ≤ s) (hn : 1 ≤ n) (hL : 1 ≤ L) (t : ℕ)
    (w : List (Option I)) :
    (∑ z ∈ admitted p s t n L w, weight s z) ≤
      limit s t n + (L:ℝ)^3 * (box t).card * (2*(s:ℝ))^4 :=
  picked_upper (weight_nonneg _) (limit_pos hs hn _) (by positivity) (step p s L t hL) w

theorem successful_ge (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hw : width L * t ≤ s) (hu : n * (8*t) ≤ s)
    {w : List (Option I)} (hc : Crosses p s w) :
    limit s t n ≤ 2 * (16 * ((L+1:ℕ):ℝ)^3) * ∑ z ∈ successful p s t n L w, weight s z := by
  have ht' := (Nat.le_mul_of_pos_left _ hn).trans hu
  refine useful_lower (weight_nonneg _) (limit_pos hs hn _) (by positivity) ?_
    (fun w => (spread p s w L t).trans (add_le_add le_rfl (edge hs hn hw)))
    (hc.lower ht hL (by omega) hu)
  intro z i h
  cases i with
  | none => exact False.elim h
  | some i => exact Cut.box_subset (Nat.le_mul_of_pos_left t hL) h

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
