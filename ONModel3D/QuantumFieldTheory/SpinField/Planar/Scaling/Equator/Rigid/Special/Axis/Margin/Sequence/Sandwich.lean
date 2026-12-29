module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
import Mathlib.Tactic.Ring

/-! Repeated heat sandwiches put the readings at the odd multiples of the heat time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence

open Critical MeasureTheory NonGaussian QFTInfra.Foundation
open Recovery.Plane (space)
open Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped BigOperators ComplexInnerProductSpace Topology

variable {μ : FieldLaw 2}

/-- The two terminal gaps are `s`; the `n` interior gaps are `2*s`. -/
@[expose] def sandwichSteps (s : ℝ) (B : Reading μ zeroRecord) (n : ℕ) : Steps μ :=
  (s,B) :: List.replicate n (2*s,B) ++ [(s,Reading.one μ zeroRecord)]

theorem sandwichSteps_pos {s : ℝ} (hs : 0 < s) (B : Reading μ zeroRecord) (n : ℕ) :
    ∀ b ∈ sandwichSteps s B n, 0 < b.1 := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hs
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_replicate.mp hb with ⟨_,rfl⟩
    positivity
  · rcases List.mem_singleton.mp hb with rfl
    exact hs

private theorem value_replicate (B : Reading μ zeroRecord) (g : Field 2 → ℂ) (r s : ℝ)
    (n : ℕ) (t : ℝ) (ω : Field 2) :
    value (List.replicate n (r,B) ++ [(s,Reading.one μ zeroRecord)]) g t ω =
      (∏ j ∈ Finset.range n, (B.value (move (Pi.single 0 (t + r*((j:ℝ)+1))) ω) : ℂ)) *
        g (move (Pi.single 0 (t + r*(n:ℝ) + s)) ω) := by
  induction n generalizing t with
  | zero =>
    simp [value,Reading.one]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,value,ih,Finset.prod_range_succ']
    simp only [Nat.cast_zero,Nat.cast_succ,zero_add,mul_one]
    have ht : t + r + r*(n:ℝ) + s = t + r*((n:ℝ)+1) + s := by ring
    have hj (j : ℕ) : t + r + r*((j:ℝ)+1) = t + r*((j:ℝ)+1+1) := by ring
    simp only [ht,hj]
    ac_rfl

theorem value_sandwichSteps (s : ℝ) (B : Reading μ zeroRecord) (g : Field 2 → ℂ) (n : ℕ)
    (ω : Field 2) :
    value (sandwichSteps s B n) g 0 ω =
      (∏ j ∈ Finset.range (n+1), (B.value (move (Pi.single 0 (s + 2*s*(j:ℝ))) ω) : ℂ)) *
        g (move (Pi.single 0 (2*s*((n:ℝ)+1))) ω) := by
  rw [sandwichSteps,List.cons_append,value,zero_add,value_replicate,Finset.prod_range_succ']
  simp only [Nat.cast_zero,Nat.cast_succ,mul_zero,add_zero]
  rw [show s + 2*s*(n:ℝ) + s = 2*s*((n:ℝ)+1) by ring]
  ac_rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Filter.Tendsto (fun n => law ν S z (a n)) Filter.atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hn in
theorem expect_sandwichSteps {s : ℝ} (hs : 0 < s) (B : Reading μ zeroRecord) (n : ℕ)
    (f g : space μ) :
    ⟪f,word (fun t => translation hν hS ha hl (Pi.single 0 t)) (sandwichSteps s B n) g⟫ =
    ∫ ω, (starRingEnd ℂ (f.val ω)) *
      (∏ j ∈ Finset.range (n+1), (B.value (move (Pi.single 0 (s + 2*s*(j:ℝ))) ω) : ℂ)) *
      g.val (move (Pi.single 0 (2*s*((n:ℝ)+1))) ω) ∂μ.toMeasure := by
  have h := expect hν hS ha hl hn (Reading.one μ zeroRecord) (sandwichSteps s B n)
    (sandwichSteps_pos hs B n) f g
  rw [Reading.one_multiplier] at h
  simpa only [value_sandwichSteps,Reading.one,Complex.ofReal_one,mul_one,
    mul_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
end
