module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Advance

/-! The same record is kept on the distant end through all six face
changes. Each intermediate rectangle stays between the original
rectangle and its fixed enlargement. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip

open Finset NonGaussian MeasureTheory
open Stress.Fixed.Construction.Displacement.Report
open Layer (rect cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : ℝ}
    {n m k M : ℕ} {e : Site × Site}

def stage (e : Site × Site) (k : ℕ) (I : Finset (Fin 3 × Bool)) : Site × Site :=
  (fun i => if (i,false) ∈ I then e.1 i - k else e.1 i,
   fun i => if (i,true) ∈ I then e.2 i + k else e.2 i)

theorem stage_empty (e : Site × Site) (k : ℕ) : stage e k ∅ = e := by simp [stage]

theorem stage_full (e : Site × Site) (k : ℕ) : stage e k univ = inflate e k := by
  simp [stage,inflate]

def advance (e : Site × Site) (k : ℕ) (I : Finset (Fin 3 × Bool)) (p : Fin 3 × Bool) :
    Motion := ⟨stage e k I,p.1,p.2,k⟩

theorem intermediate (e : Site × Site) (k : ℕ) (I : Finset (Fin 3 × Bool)) (p : Fin 3 × Bool) :
    (advance e k I p).Between e := by
  intro i
  simp only [advance,stage]
  split_ifs <;> omega

theorem stage_insert (e : Site × Site) (k : ℕ)
    {I : Finset (Fin 3 × Bool)} {p : Fin 3 × Bool} (hp : p ∉ I) :
    stage e k (insert p I) = (advance e k I p).enlarged := by
  obtain ⟨j,b⟩ := p
  apply Prod.ext <;> funext i <;> by_cases h : i = j <;> cases b <;>
    simp [Motion.enlarged,advance,stage,h,hp]


theorem all_faces (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hc : White.Predict.Budget.Bound ν n 9 A)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : m*k ≤ n)
    (hs : Size e n M) (B : Finset Site) (I : Finset (Fin 3 × Bool)) :
    let b := ((M:ℝ)+2)^3 * A / m
    let R := rect (stage e k I)
    (Disjoint B (rect (inflate e (12*n))) →
      cmi ν ∅ B R ≤ cmi ν ∅ B (rect e) + I.card*b) ∧
    (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
      cmi ν ∅ B (Ω \ rect e) ≤ cmi ν ∅ B (Ω \ R) + I.card*b) := by
  induction I using Finset.induction_on with
  | empty => simp [stage_empty]
  | @insert p I hi ih =>
    dsimp only
    rw [stage_insert e k hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hh := (advance e k I p).advance hν hA hc hn hm hp (intermediate e k I p) hs B
    constructor
    · intro hb
      have h := hh.1 hb
      change cmi ν ∅ B _ ≤ cmi ν ∅ B (rect (stage e k I)) + _ at h
      linarith only [ih.1 hb,h]
    intro hb Ω hΩ
    have h := hh.2 hb Ω hΩ
    change cmi ν ∅ B (Ω \ rect (stage e k I)) ≤ cmi ν ∅ B _ + _ at h
    linarith only [ih.2 hb Ω hΩ,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip
