module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Linear

/-! Read the entire ordinary bridge ending at the designated negative
label v before the other response is evaluated. The two summands
distinguish the starting labels even when their locations coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian.Bridge Current.Twist.Row.Label

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (x x' u v : I)

def see (F : (I → ℝ) → ℝ) : ℝ :=
  Moment.attach G q x x' v u F + Moment.attach G q x' x v u F

theorem see_one (hq : 0 ≤ q) (hu : q ≤ 1) :
    see G q x x' u v (fun _ => 1) = Arrival.four G x x' u v q := by
  rw [see, Moment.pair_split G q x x' u v hq]
  simp only [Moment.attach, one_mul]
  rw [Chain.switch G hq hu x' v x u, add_comm]

variable {q} {F H : (I → ℝ) → ℝ}

theorem see_nonneg (hq : 0 ≤ q) (hf : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    0 ≤ see G q x x' u v F :=
  add_nonneg (Moment.attach_nonneg G _ _ _ _ hq hf) (Moment.attach_nonneg G _ _ _ _ hq hf)

theorem see_add (hq : 0 ≤ q) (hf : Continuous F) (hh : Continuous H) :
    see G q x x' u v (fun r => F r + H r) =
      see G q x x' u v F + see G q x x' u v H := by
  simp only [see, Moment.attach_add _ _ _ _ _ hq hf hh]
  exact add_add_add_comm ..

theorem see_mul (q : I → ℝ) (b : ℝ) (F : (I → ℝ) → ℝ) :
    see G q x x' u v (fun r => b * F r) = b * see G q x x' u v F := by
  simp only [see, Moment.attach_scale, mul_add]

theorem see_sum (hq : 0 ≤ q) (D : Finset α) {f : α → (I → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    see G q x x' u v (fun r => ∑ i ∈ D, f i r) =
      ∑ i ∈ D, see G q x x' u v (f i) := by
  simp only [see, Moment.attach_sum _ _ _ _ _ hq D hf, Finset.sum_add_distrib]

theorem see_clock (hq : 0 ≤ q) (D : Finset α) (P : α → I) :
    see G q x x' u v (clock q D P) =
      ∑ i ∈ D, see G q x x' u v (fun r => q (P i) - r (P i)) :=
  see_sum G x x' u v hq D (f := fun i r => q (P i) - r (P i))
    (fun _ => continuous_const.sub (continuous_apply _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
end
