module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
import Mathlib.Tactic.Ring

/-! The signed reading is linear in the insertion even before taking coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Reference Finset PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (w : List Signal.Mark)

def signed (x : X) : ((↥(box (j^2)) → A) → Direction) →ₗ[Direction] Direction where
  toFun g := pair (read U s j x) (product j w m) (g ∘ core j w) * normalize m U s j w x
  map_add' f g := by
    simp only [pair,read,Function.comp_apply,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  map_smul' c g := by
    simp only [pair,read,Function.comp_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have hf {α : Type} [Fintype α] (a b d : α → Direction) :
        (∑ i, a i * (c*b i*d i)) = c * ∑ i, a i * (b i*d i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hg {α : Type} [Fintype α] (a b : α → Direction) :
        (∑ i, a i * (c*b i)) = c * ∑ i, a i * b i := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hf,hg]
    ring

theorem signed_coeff (x : X) (g : (↥(box (j^2)) → A) → Direction) (c : ℝ) (n : ℕ) :
    coeff n (signed m U s j w x (C c • g)) = c * coeff n (signed m U s j w x g) := by
  rw [map_smul,smul_eq_mul,coeff_C_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
