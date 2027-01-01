module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Payoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Observation

/-! The raw sign and the independent two-sign product are both
binary probes on the original letter cylinder. The selected
output retains its full private report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Recovery.Letter
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {b : ℕ}
    (K : Channel b (A × Tag.Bits))
    (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark)
    (i : Index w) (r : ℝ)

local notation "T" => panel K Y (fun c y => r * Tag.mark c y) w
local notation "V" => sites K Y w
local notation "B" => A × Tag.Bits

def signAt (x : ↥V → B) :=
  (x ⟨(w.get i).1,included K Y w i (by simp [support])⟩).2 (w.get i).2.2

def equalAt (x : ↥V → B) : Bool :=
  (x ⟨0,included K Y w i (by simp [support])⟩).2 0 ==
    (x ⟨axis (w.get i).2.1,included K Y w i (by simp [support])⟩).2 0

omit [Nonempty A] in
theorem sign_pair (x : ↥V → B) :
    r^2 * Tag.sign (equalAt K Y w i x) =
      reference K Y (fun c y => r * Tag.mark c y) w i x := by
  have he (a b : Bool) : Tag.sign (a == b) = Tag.sign a * Tag.sign b := by
    cases a <;> cases b <;> simp [Tag.sign]
  rw [equalAt,he,reference]
  unfold Tag.mark
  ring

def reported (z : Output Y w B i) (b : Bool) (x : ↥V → B) :=
  if b = signAt K Y w i x then singleDraw K Y w i z x else 0

def compared (b : Bool) (x : ↥V → B) : ℝ :=
  if b = equalAt K Y w i x then 1 else 0

omit [Nonempty A] in
theorem reported_sum (z : Output Y w B i) (x : ↥V → B) :
    ∑ b, reported K Y w i z b x = singleDraw K Y w i z x := by
  simp [reported]

omit [Nonempty A] in
theorem reported_mark (z : Output Y w B i) (x : ↥V → B) :
    ∑ b, r * Tag.sign b * reported K Y w i z b x =
      singleDraw K Y w i z x * marker K Y (fun c y => r * Tag.mark c y) w i x := by
  simp only [reported,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [mul_comm]
  rfl

omit [Nonempty A] in
theorem compared_mark (x : ↥V → B) :
    ∑ b, r^2 * Tag.sign b * compared K Y w i b x =
      reference K Y (fun c y => r * Tag.mark c y) w i x := by
  simp only [compared,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true]
  exact sign_pair K Y w i r x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
