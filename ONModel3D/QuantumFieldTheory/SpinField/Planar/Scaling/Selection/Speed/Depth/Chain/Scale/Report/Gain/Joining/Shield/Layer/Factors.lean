module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Bias
import Mathlib.Tactic.NormNum

/-! Reindex local positive factors by the private vertex at which
their input is read. Only the scalar normalization is external. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}


variable {B : Board Λ A} {Z : Type} [Fintype Z]

namespace Bias

def plain (B : Board Λ A) : Bias B where
  terms := ∅
  external _ := 1
  factor _ _ := 1
  local_eq _ _ _ _ _ := rfl

theorem plain_weight (x : Draw Λ (∀ i, A i)) : (plain B).weight x = 1 := by
  simp [weight,plain]

variable (a : Z ↪ I) (p : Z → Draw Λ (∀ i, A i) → ℝ)

def place (i : I) (x : Draw Λ (∀ i, A i)) :=
  if h : ∃ z, a z = i then ENNReal.ofReal (p h.choose x) else 1

theorem placed (z : Z) (x : Draw Λ (∀ i, A i)) : place a p (a z) x = ENNReal.ofReal (p z x) := by
  have h : ∃ y, a y = a z := ⟨z,rfl⟩
  rw [place,dite_eq_left h,a.injective h.choose_spec]

def factors (D : ℝ) (h : ∀ z x y, B.Inputs (a z) x y → p z x = p z y) : Bias B where
  terms := univ.map a
  external _ := (ENNReal.ofReal D)⁻¹
  factor := place a p
  local_eq := by
    intro i hi x y he
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi
    rw [placed,placed,h z x y he]

theorem factors_weight {D : ℝ} (hD : 0 < D)
    (h : ∀ z x y, B.Inputs (a z) x y → p z x = p z y)
    (x : Draw Λ (∀ i, A i)) (hp : ∀ z, 0 ≤ p z x) :
    (factors a p D h).weight x = ENNReal.ofReal ((∏ z, p z x)/D) := by
  rw [ENNReal.ofReal_div_of_pos hD,ENNReal.ofReal_prod_of_nonneg (fun z _ => hp z),
    div_eq_mul_inv,mul_comm]
  unfold weight factors
  simp only [prod_map,placed]

end Bias

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
