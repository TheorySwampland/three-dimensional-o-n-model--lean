module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Mass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Opening one site gives a centered increment. Only the reference table is positive. The inner insertion can have either sign and need not be a bounded letter function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open scoped Classical

variable {I Ω : Type} [Fintype Ω] {a : I → Ω → ℝ} {p q : Ω → ℝ} {E : Finset I} {i : I}

def ratio (a : I → Ω → ℝ) (p q : Ω → ℝ) (E : Finset I) :=
  read a q E / read a p E

def varied (a : I → Ω → ℝ) (q : Ω → ℝ) (i : I) (x : Ω) :=
  q x * (a i x - 1)

def response (a : I → Ω → ℝ) (p q : Ω → ℝ) (i : I) (E : Finset I) :=
  ratio a p (varied a q i) E - ratio a p q E * ratio a p (varied a p i) E

theorem read_insert (a : I → Ω → ℝ) (q : Ω → ℝ) (hi : i ∉ E) :
    read a q (insert i E) = read a q E + read a (varied a q i) E := by
  unfold read
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_insert hi,varied]
  ring

theorem step (a : I → Ω → ℝ) (p q : Ω → ℝ) (hi : i ∉ E)
    (h : 0 < read a p E) (h' : 0 < read a p (insert i E)) :
    ratio a p q (insert i E) - ratio a p q E =
      response a p q i E * (read a p E / read a p (insert i E)) := by
  unfold response ratio
  field_simp
  rw [read_insert a q hi,read_insert a p hi]
  ring

theorem mass_ratio (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x) (hi : i ∉ E)
    (h' : 0 < read a p (insert i E)) :
    read a p E / read a p (insert i E) ≤ 2 := by
  rw [div_le_iff₀ h']
  have hd : Disjoint E {i} := disjoint_singleton_right.mpr hi
  have hu := omit_bound ha hp hd zero_le_one (g := fun _ => 1) (fun _ => abs_one.le)
  rw [union_comm,singleton_union,card_singleton,pow_one,one_mul] at hu
  exact (le_abs_self _).trans (by simpa only [mul_one] using hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
