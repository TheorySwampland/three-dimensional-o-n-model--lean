module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Residual

/-! After averaging the initial private letters, disjoint input
regions give conditionally independent selected and exterior draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

open UniqueCFT.Report (Reads)
variable (i : Index w)

def remainingLaw (x : Ω) : Law (Remaining Y w A i) where
  mass t := observe U V (fun y => (residual K Y w i y).mass t) x
  positive t := by
    have := (array U V x).nonempty
    exact sum_pos (fun y _ => mul_pos ((array U V x).positive y)
      ((residual K Y w i y).positive t)) univ_nonempty
  total := by
    simp only [observe,Law.mean]
    rw [sum_comm]
    simp only [← mul_sum,Law.total,mul_one]

theorem factor (hd : ∀ j, j ≠ i →
    Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    (x : Ω) (o : R) :
    (device K Y w U x).mass o = observe U V (singleDraw K Y w i (o i)) x *
      (remainingLaw K Y w U i x).mass ((remainder Y w i o).2) := by
  change (array U V x).mean (joint K Y w o) = _
  rw [show joint K Y w o = fun y => singleDraw K Y w i (o i) y *
      (residual K Y w i y).mass (fun j => o j.val) from funext (residual_split K Y w i o)]
  exact Law.array_disjoint (focused_read K Y w i (o i)) (other_read K Y w i hd
    (fun j => o j.val)) disjoint_compl_right (fun j : ↥V => U.read x j.val)

theorem factor_mean (hd : ∀ j, j ≠ i →
    Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    (x : Ω) (z : Output Y w A i) (g : Remaining Y w A i → ℝ) :
    (device K Y w U x).mean (fun o =>
      if o i = z then g (fun j => o j.val) else 0) =
      observe U V (singleDraw K Y w i z) x * (remainingLaw K Y w U i x).mean g := by
  let e := remainder (A := A) Y w i
  rw [Law.mean,← e.symm.sum_comp,Fintype.sum_prod_type_right]
  have h (t : Output Y w A i × Remaining Y w A i) :
      e.symm t i = t.1 ∧ (fun j : Other w i => e.symm t j.val) = t.2 := by
    exact ⟨congrArg Prod.fst (e.apply_symm_apply t),congrArg Prod.snd (e.apply_symm_apply t)⟩
  have hr (t : Output Y w A i × Remaining Y w A i) :
      (remainder Y w i (e.symm t)).2 = t.2 := congrArg Prod.snd (e.apply_symm_apply t)
  rw [Law.mean,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single z]
  · rw [factor K Y w U i hd,hr,(h _).1,(h _).2,ite_eq_left rfl,mul_assoc]
  · intro a _ ha
    rw [(h _).1,ite_eq_right ha,mul_zero]
  exact fun hn => (hn (mem_univ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
