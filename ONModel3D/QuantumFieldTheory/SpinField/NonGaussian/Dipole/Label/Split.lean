module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Pad
import Mathlib.Tactic.Abel

/-! Transfer one unit of a positive double charge into an auxiliary
copy carrying every negative double center. The three terms correspond
to a receiving center, an ordinary negative end, or a sampled end from
the auxiliary copy. Each sampled end belongs to a single output. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

local macro "balance" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul,ofMul_pow,ofMul_one]
             abel))

theorem fixed_tail (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (P N : List Slot) (Y : List Site) :
    reading ν s q P (N ++ Y.map Slot.fixed) = reading ν s (q / labels Y) P N := by
  have he (F : List Site → ℝ) :
      sample s (N ++ Y.map Slot.fixed) F = sample s N (fun n => F (n++Y)) := by
    induction N generalizing F with
    | nil =>
      simp only [List.nil_append, sample_nil]
      induction Y generalizing F with
      | nil => rfl
      | cons y Y ih => simp only [List.map_cons, sample_cons, avg_fixed, ih]
    | cons b N ih => simp only [List.cons_append,sample_cons,ih]
  simp only [reading,he,labels_append]
  congr 1
  funext p
  congr 1
  funext n
  congr 1
  balance

theorem auxiliary_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (x : Site) (Y : List Site) :
    auxiliary ν s x Y = reading ν s (evaluation x / labels Y)
      (Y.map Slot.window) [.window x] := by
  rw [auxiliary, reading_pos, avg_fixed, one_mul, ← fixed_tail]
  rfl

private theorem fixed_second (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (x : Site) (b : Slot) (P N : List Slot) :
    reading ν s q (b::.fixed x::P) N = reading ν s (q * evaluation x) (b::P) N := by
  rw [reading_pos,reading_pos _ _ _ b]
  apply congrArg (avg s b)
  funext u
  rw [reading_pos,avg_fixed,mul_right_comm]

theorem transfer (hν : IsFreeBoundaryState β ν) (s : ℕ)
    (x : Site) (X Y : List Site) (P N : List Slot) :
    value ν s (x::X) Y P N * auxiliary ν s x Y ≤
      cut Y (fun y Z => value ν s X Z (.fixed x::P) (.fixed y::N) *
        value ν s [x] [y] (Y.map Slot.window) (.window x::Z.map Slot.fixed)) +
      cut N (fun b Q => value ν s X Y (.fixed x::P) Q *
        value ν s [x] [] (Y.map Slot.window) (b::.window x::Y.map Slot.fixed)) +
      cut (Y.map Slot.window) (fun b Q => value ν s X Y (b::.fixed x::P) N *
        value ν s [x] [] Q (.window x::Y.map Slot.fixed)) := by
  let A := doubles (x::X) Y
  let B := evaluation x / labels Y
  have hab : A / B = evaluation x * labels (X++X) / labels Y := by
    simp only [A,B,doubles,labels_cons,labels_append]
    balance
  have ha : A / evaluation x = doubles X Y * evaluation x := by
    simp only [A,doubles,labels_cons]
    balance
  have hb : B * evaluation x = doubles [x] [] / labels Y := by
    simp only [B,doubles,labels_cons,labels_nil]
    balance
  rw [auxiliary_eq]
  refine (exchange hν s A B x (X++X) Y hab P N (Y.map Slot.window) [.window x]).trans_eq ?_
  unfold value
  rw [ha,hb]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (cut_congr ?_) (cut_congr ?_)) (cut_congr ?_)
  · intro y Z hy
    have hu : A * evaluation y / evaluation x = doubles X Z * evaluation x / evaluation y := by
      simp only [A,doubles,labels_cons,label_remove hy]
      balance
    have hv : doubles [x] [] / labels Y / evaluation y = doubles [x] [y] / labels Z := by
      simp only [doubles,labels_cons,labels_nil,label_remove hy]
      balance
    rw [hu,hv,← fixed_tail,reading_pos,avg_fixed,reading_neg,avg_fixed]
    rfl
  · intro b Q _
    rw [← fixed_tail,reading_pos,avg_fixed]
    rfl
  · intro b Q _
    rw [← fixed_tail, fixed_second]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
