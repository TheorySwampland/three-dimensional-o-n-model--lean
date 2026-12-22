module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Background

/-! The test of the actual alpha trail, summed against the same delta
orientation for every test. The two original copies contribute a common
factor `C(P)^2`; no normalization by a weight of a particular word or by
the probability of visiting either mark is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation Switch

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E} {J : E → ℝ}
  {P : Charge I} {i j : I}

private theorem mass_dominated (hJ : ∀ e, 0 ≤ J e)
    {F G : List (I × I) → ℝ} {s : ℝ} (hG : Mass g J G s)
    (h0 : ∀ l, 0 ≤ F l) (h : ∀ l, F l ≤ G l) :
    ∃ t, Mass g J F t := by
  have hL (n : ℕ) (l : List (I × I)) : 0 ≤ layer g J F n l := by
    induction n generalizing l with
    | zero => exact h0 l
    | succ n ih =>
      exact Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg zero_le_two (hJ e)) (ih _)
  unfold Mass at *
  refine ⟨_,(Summable.of_nonneg_of_le ?_ ?_ hG.summable).hasSum⟩
  · exact fun n => div_nonneg (mul_nonneg (by positivity) (hL n _)) (sq_nonneg _)
  · exact fun n => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (layer_mono g hJ h n []) (by positivity)) (sq_nonneg _)

variable [DecidableEq I]

/-- The normalized value of a convergent trail reading in background `P`. -/
def Reading (g : Graph I E) (J : E → ℝ) (P : Charge I) (i j : I)
    (f : List I → ℝ) (s : ℝ) : Prop :=
  Mass g J (fun l => trail l i j f * orient l ((P * evaluation i / evaluation j) / P⁻¹))
    (s * fourier g.charge J P ^ 2)

variable {f k : List I → ℝ} {s t : ℝ}

namespace Reading

theorem total (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I) :
    Reading g J P i j (fun _ => 1) (Switch.background g J P i j) := by
  simp only [Reading,trail_total]
  exact Mass.background_total g hJ P hp i j

theorem visit (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j x : I) :
    Reading g J P i j (hit x) (Switch.background g J P i x * Switch.background g J P x j) := by
  simp only [Reading,trail_hit]
  exact Mass.background_hit g hJ P hp i j x

theorem add (hf : Reading g J P i j f s) (hk : Reading g J P i j k t) :
    Reading g J P i j (fun w => f w + k w) (s+t) := by
  simp only [Reading,trail_add,add_mul]
  exact Mass.add hf hk

theorem const_mul (hf : Reading g J P i j f s) (c : ℝ) :
    Reading g J P i j (fun w => c * f w) (c*s) := by
  simp only [Reading,trail_const_mul,mul_assoc c]
  exact Mass.const_mul hf c

theorem sum {α : Type*} (A : Finset α) {F : α → List I → ℝ} {z : α → ℝ}
    (hf : ∀ a ∈ A, Reading g J P i j (F a) (z a)) :
    Reading g J P i j (fun w => ∑ a ∈ A, F a w) (∑ a ∈ A, z a) := by
  simp only [Reading,trail_sum,Finset.sum_mul]
  exact Mass.sum A hf

theorem mono (hf : Reading g J P i j f s) (hk : Reading g J P i j k t)
    (hJ : ∀ e, 0 ≤ J e) (hp : 0 < fourier g.charge J P) (h : ∀ w, f w ≤ k w) :
    s ≤ t := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact Mass.mono hf hk hJ fun l => mul_le_mul_of_nonneg_right
    (trail_mono l i j h) (orient_nonneg l _)

theorem nonneg (hf : Reading g J P i j f s) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (h : ∀ w, 0 ≤ f w) : 0 ≤ s := by
  apply nonneg_of_mul_nonneg_left _ (pow_pos hp 2)
  exact Mass.nonneg hf hJ fun l => mul_nonneg (trail_nonneg l i j h) (orient_nonneg l _)

/-- A bounded nonnegative reading on the same path has finite mass. -/
theorem dominated (hk : Reading g J P i j k t) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (h0 : ∀ w, 0 ≤ f w) (h : ∀ w, f w ≤ k w) :
    ∃ z, Reading g J P i j f z := by
  obtain ⟨v,hv⟩ := mass_dominated hJ (F := fun l => trail l i j f *
      orient l ((P * evaluation i / evaluation j) / P⁻¹)) hk
    (fun l => mul_nonneg (trail_nonneg _ _ _ h0) (orient_nonneg l _))
    (fun l => mul_le_mul_of_nonneg_right (trail_mono _ _ _ h) (orient_nonneg l _))
  refine ⟨v / fourier g.charge J P ^ 2,?_⟩
  rw [Reading,div_mul_cancel₀ _ (pow_pos hp 2).ne']
  exact hv

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
