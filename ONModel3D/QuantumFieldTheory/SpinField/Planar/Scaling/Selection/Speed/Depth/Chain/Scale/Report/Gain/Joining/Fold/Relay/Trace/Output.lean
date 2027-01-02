module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the prediction error, uniform bound and volume-weighted free first moment on a single terminal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

def Output (Q : Model (↥V → A)) (P : Panel (↥V → A)) (k : ℕ) (r w : ℝ)
    (X : (↥V → A) → Direction) (c e z : ℝ) :=
  ∃ f, Prediction Q k r P.region P.kernel X f c e ∧ w*P.charge.mass k r f ≤ z

namespace Output

theorem mono (h : Output Q P k r w X c e z) (hc : c ≤ c') (he : e ≤ e') (hz : z ≤ z') :
    Output Q P k r w X c' e' z' := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf.mono (Set.Subset.refl _) hc he,hm.trans hz⟩

theorem sum {I : Type} [Fintype I] {F : I → (↥V → A) → Direction}
    {b a u : I → ℝ} (hw : 0 ≤ w) (h : ∀ i, Output Q P k r w (F i) (b i) (a i) (u i)) :
    Output Q P k r w (∑ i, F i) (∑ i, b i) (∑ i, a i) (∑ i, u i) := by
  unfold Output at h
  choose f hf hm using h
  refine ⟨_,Prediction.sum hf,le_trans ?_ (sum_le_sum fun i _ => hm i)⟩
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hw
  simp only [Scalar.Charge.mass,Scalar.Charge.mean]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (map_sum_le_sum ..) (P.charge.positive i)

theorem total {I : Type} [Fintype I] {F : I → (↥V → A) → Direction}
    (hw : 0 ≤ w) (h : ∀ i, Output Q P k r w (F i) c e z) :
    Output Q P k r w (∑ i, F i) (Fintype.card I*c) (Fintype.card I*e)
      (Fintype.card I*z) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum hw h

theorem add (h : Output Q P k r w X c e z) (g : Output Q P k r w Y c' e' z') (hw : 0 ≤ w) :
    Output Q P k r w (X+Y) (c+c') (e+e') (z+z') := by
  have ha : ∀ i : Bool, Output Q P k r w (if i then X else Y)
      (if i then c else c') (if i then e else e') (if i then z else z') := by
    rintro (_|_) <;> simp only [Bool.false_eq_true,↓reduceIte] <;> assumption
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] using sum hw ha

end Output

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
