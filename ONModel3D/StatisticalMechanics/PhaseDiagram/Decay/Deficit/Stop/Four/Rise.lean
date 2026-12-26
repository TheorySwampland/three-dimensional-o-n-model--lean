module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Scalar

/-! Restriction of the rising rows to the third grade, with a positive-grade mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

variable {Λ : Scale V} {J : ℕ} {τ : ℝ}

/-- The corresponding mark restricted to positive grades. -/
def trim (I : Option (Set V)) := some (I.getD Set.univ)

omit [Fintype V] [DecidableEq V] in
theorem trim_mark [NeZero d] (I : Option (Set V)) (x : Fin d → V) :
    Marked (trim I) x ↔ Marked I x := by
  cases I <;> simp [Lift.marked_test,Lift.test,trim]

/-- Future endpoint mass is carried by sites ahead of the observed face. -/
def Ahead (site : Fin K → V) (m : ℕ) (Λ : Scale V) : Prop :=
  ∀ k : Fin K, ∀ x : Fin 3 → V, ∀ e : Fin (K+1), k.val < e.val → mass site m x e ≠ 0 →
    ∀ i, Λ.height (site k) ≤ Λ.height (x i)

omit [Fintype V] in
theorem Ahead.rise (h : Ahead site m Λ) (hL : 3 < Λ.L)
    (k : Fin K) (x : Fin 3 → V) (e : Fin (K+1))
    (he : k.val < e.val) (hx : mass site m x e ≠ 0) :
    Rising Λ.A Λ.L Λ.T site Λ.height k x := by
  refine ⟨h k x e he hx,.inr ⟨0,?_⟩⟩
  rw [Shape.load,Icc_eq_empty (by omega),sum_empty,mul_zero]
  exact Nat.cast_nonneg _

variable (φ : ℕ → (r : ℕ) → (Fin r → V) → ℝ) (g : Fin K → ℝ)

omit [Fintype V] in
theorem row_eq (h : Ahead site m Λ) (hL : 3 < Λ.L) (hJ : 4 ≤ J) (I : Option (Set V))
    (k : Fin K) (x : Fin 3 → V) (e : Fin (K+1)) :
    let a : Cell J K V := ⟨⟨3,by omega⟩,x,e⟩
    riseRow site m Λ.A Λ.L Λ.T Λ.height Λ.v (fun k => g k ^ 2) (trim I) φ k a ^ 2 =
      Joint.present site m J Λ k I a ^ 2 * (g k * φ k 4 (Fin.cons (site k) x))^2 := by
  let a : Cell J K V := ⟨⟨3,by omega⟩,x,e⟩
  dsimp only
  simp only [riseRow,Joint.present,labelWeight,Report.final,trim_mark]
  by_cases hx : mass site m x e = 0
  · have hc : coef site m Λ.A Λ.L Λ.T Λ.height Λ.v a = 0 := by
      simp [coef,a,hx]
    simp only [show coef site m Λ.A Λ.L Λ.T Λ.height Λ.v
      (⟨⟨3,by omega⟩,x,e⟩ : Cell J K V) = 0 from hc,mul_zero,zero_mul,ite_self,zero_pow two_ne_zero]
  by_cases he : k.val < e.val
  · by_cases hm : Marked I x
    · simp only [he,hm,h.rise hL k x e he hx,hJ,and_self,ite_true,mul_pow,Real.sq_sqrt (sq_nonneg _)]
      ring
    · simp [hm]
  · simp [he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
