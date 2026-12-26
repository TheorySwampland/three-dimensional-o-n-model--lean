module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Unit

/-! Common domination for a scalar observation on the live rows. Only the first diagonal
block needs a bound from the paired controller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {u : ℝ}

theorem cover_unit {O Y : Type} [Fintype Y] [DecidableEq Y] (M : O → Matrix Y Unit ℝ)
    {D : Matrix Y Y ℝ} (h : ∀ j, Below (M j * (M j)ᵀ) D) :
    Lift.Cover M (√(norm 4 D)) := by
  refine Lift.cover_of_gram (U := fun j => (M j)ᵀ) (V := fun _ => (1 : Matrix Unit Unit ℝ))
    (X := D) (Z := 1) (fun j => ?_) (fun _ => ?_) (fun j => ?_) ?_
  · rw [transpose_transpose]
    exact h j
  · rw [transpose_one,mul_one]
    exact Below.refl _
  · rw [transpose_transpose,Matrix.mul_one]
  · rw [unit_one,mul_one]

namespace Column

variable (B : Column S V)

/-- At the input of an insertion, retain the reading on live steps only. -/
def input (ξ : Record K) (k : Fin K) (a : Entry V) (_ : Unit) : ℝ :=
  if k.val < S.time ξ then T.single B.Q B.F k.val ξ a else 0

/-- The current column with the projections for the observation. -/
def current (m J : ℕ) (Λ : Scale V) (I : Option (Set V)) (ξ : Record K) (k : Fin K) :=
  Lift.cellRows B.site m J Λ I k.val (B.input ξ k)

omit [Fintype V] in
theorem current_eq (I : Option (Set V)) (ξ : Record K) (k : Fin K) (hk : k.val < S.time ξ) :
    B.current m J Λ I ξ k = vector (fun a =>
      (if k.val < Report.final a then weight B.site m J Λ I a else 0) *
        T.single B.Q B.F k.val ξ (Report.table a)) := by
  ext a c
  simp only [current,Lift.cellRows,vector,Matrix.of_apply,input,ite_eq_left hk,weight]
  split_ifs <;> simp

theorem current_below (I : Option (Set V)) (ξ : Record K) (k : Fin K)
    (hk : k.val < S.time ξ) :
    Below (B.current m J Λ I ξ k * (B.current m J Λ I ξ k)ᵀ)
      (Schatten.lift Report.final (weight B.site m J Λ I) Report.table k (T.pairTable B.Q k ξ)) := by
  let w := weight B.site m J Λ I
  let d := fun a => if k.val < Report.final a then w a else 0
  have h : Schatten.lift Report.final w Report.table k (T.pairTable B.Q k ξ) =
      groupMatrix d Report.table (T.pairTable B.Q k ξ) := by
    ext a b
    simp only [Schatten.lift,groupMatrix,of_apply,d]
    by_cases ha : k.val < Report.final a <;> by_cases hb : k.val < Report.final b <;> simp [ha,hb]
  rw [h,B.current_eq I ξ k hk]
  exact B.outer d Report.table hk.le

theorem covered (I : Option (Set V)) (ξ : Record K) {D : Matrix (Cell J K V) (Cell J K V) ℝ}
    (hd : D.PosSemidef)
    (h : ∀ k : Fin K, k.val < S.time ξ → Below
      (Schatten.lift Report.final (weight B.site m J Λ I) Report.table k (T.pairTable B.Q k ξ)) D) :
    Lift.Cover (B.current m J Λ I ξ) (√(norm 4 D)) := by
  refine cover_unit _ fun k => ?_
  by_cases hk : k.val < S.time ξ
  · exact (B.current_below I ξ k hk).trans (h k hk)
  · have h₁ : B.current m J Λ I ξ k = 0 := by
      ext a c
      simp [current,Lift.cellRows,input,hk]
    rw [h₁,Matrix.zero_mul]
    exact below_zero hd

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
