module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel

/-! The quadratic estimate is taken on one and the same open trail,
not on two independent draws conditioned on the orientation counts.
This matters for `switch/window.md` (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {J : E → ℝ} {P : Charge I} {i j : I} {B : I → I → ℝ}

/-- Both tests run on the single word from the alpha layer. -/
def Joint (g : Graph I E) (J : E → ℝ) (P : Charge I) (i j : I) (B : I → I → ℝ) : Prop :=
  ∀ x y, Reading g J P i j (fun w => hit x w * hit y w) (B x y)

theorem exists_joint (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I) : ∃ B, Joint g J P i j B := by
  have h (x y : I) : ∃ t, Reading g J P i j (fun w => hit x w * hit y w) t :=
    (Reading.visit g hJ P hp i j x).dominated hJ hp
      (fun w => mul_nonneg (hit_nonneg x w) (hit_nonneg y w))
      (fun w => mul_le_of_le_one_right (hit_nonneg x w) (hit_le_one y w))
  choose B hB using h
  exact ⟨B,hB⟩

theorem Joint.le_visit (h : Joint g J P i j B) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (x y : I) :
    B x y ≤ Switch.background g J P i x * Switch.background g J P x j :=
  (h x y).mono (Reading.visit g hJ P hp i j x) hJ hp
    (fun w => mul_le_of_le_one_right (hit_nonneg x w) (hit_le_one y w))

/-- Positivity of the integrated square after an arbitrary constant
shift. The mark weights can have either sign at this step. -/
theorem Joint.variance (h : Joint g J P i j B) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) : Variance (Switch.background g J P) i j B := by
  intro s w t
  let K := Switch.background g J P
  have h₀ := (Reading.total g hJ P hp i j).const_mul (t*t)
  have h₁ : Reading g J P i j (fun l => ∑ x ∈ s, w x * hit x l)
      (∑ x ∈ s, w x * (K i x * K x j)) :=
    Reading.sum s fun x _ => (Reading.visit g hJ P hp i j x).const_mul (w x)
  have h₂ : Reading g J P i j
      (fun l => ∑ x ∈ s, ∑ y ∈ s, w x * w y * (hit x l * hit y l))
      (∑ x ∈ s, ∑ y ∈ s, w x * w y * B x y) :=
    Reading.sum s fun x _ => Reading.sum s fun y _ => (h x y).const_mul (w x * w y)
  have hq := h₀.add (h₁.const_mul (-2*t)) |>.add h₂
  have hn := hq.nonneg hJ hp (fun l => by
    have hs : (∑ x ∈ s, ∑ y ∈ s, w x * w y * (hit x l * hit y l)) =
        (∑ x ∈ s, w x * hit x l) ^ 2 := by
      rw [sq,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        mul_mul_mul_comm _ _ _ _
    rw [hs]
    exact (sq_nonneg (t - ∑ x ∈ s, w x * hit x l)).trans_eq (by ring))
  unfold K at hn
  exact hn.trans_eq (by ring)

theorem Joint.weighted (h : Joint g J P i j B) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (hg : Exposed (Switch.background g J P) i j B) :
    Weighted (Switch.background g J P) i j :=
  hg.weighted (Switch.background_nonneg g hJ P) (Switch.background_self g P hp)
    (h.le_visit hJ hp) (h.variance hJ hp)

/-- The only comparison left for the finite labelled expansion is
the exposed-loop Gram matrix, one pair of marks at a time. -/
theorem weighted_of_gram (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I)
    (hg : ∀ x y, x ≠ y → ∀ {b : ℝ}, Reading g J P i j (fun w => hit x w * hit y w) b →
      let K := Switch.background g J P
      Gram (K i x) (K x j) (K i y * K y x) (K x y * K y j) (K i x * K x j - b)) :
    Weighted (Switch.background g J P) i j := by
  obtain ⟨B,hB⟩ := exists_joint g hJ P hp i j
  exact hB.weighted hJ hp fun x y hxy => hg x y hxy (hB x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
