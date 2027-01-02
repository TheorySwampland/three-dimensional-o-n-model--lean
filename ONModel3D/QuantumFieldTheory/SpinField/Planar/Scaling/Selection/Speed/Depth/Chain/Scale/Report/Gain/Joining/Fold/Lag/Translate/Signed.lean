module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Shift
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Translate a bounded signed series on one common law. The total-variation estimate is applied separately to the finitely many coefficients, without any factor from the number of configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate

open Filter Finset PowerSeries WordJet Reference TreeJet
open Exchange.Lift (view Move)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S : Finset Site} {a : Site} {r η M H B : ℝ}
    {F G O P : (↥S → A) → Direction}

def Tracks (a : Site) (F G : (↥S → A) → Direction) :=
  ∀ y : Site → A, F (view S (fun i => y (a+i))) = G (view S y)

omit [Fintype A] [Nonempty A] in
theorem Tracks.mul (hf : Tracks a F G) (ho : Tracks a O P) :
    Tracks a (F*O) (G*P) := fun y => congrArg₂ (· * ·) (hf y) (ho y)

theorem read_coeff {Ω : Type} [Fintype Ω] (Q : Model Ω) (F : Ω → Direction) (n : ℕ) :
    coeff n (Q.law F) = ∑ i ∈ range (n+1),
      coeff i (Q.raw (fun z => coeff (n-i) (F z))) := by
  simp only [Model.law,Model.raw,map_sum,coeff_mul_C]
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_comm

theorem coefficient {v : Direction} {i : ℕ} (hi : i ≤ k) :
    |coeff i v| ≤ testNorm k 1 v := by
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hi v

theorem Tracks.law (hf : Tracks a F G)
    (hp : Baseline U s n) (hc : Consistent U s n)
    (h : Move U s n x S k B η) (ha : ‖a‖ ≤ B) (hM : 0 < M)
    (hF : ∀ y, testNorm k 1 (F y) ≤ M) (hη : 0 ≤ η) :
    testNorm k 1 ((table hp S x).law F - (table hp S x).law G) ≤
      ((k:ℝ)+1)^2 * M * η := by
  have ht (r : ℕ) (hr : r ≤ k) :
      testNorm k 1 ((table hp S x).raw (fun y => coeff r (F y)) -
        (table hp S x).raw (fun y => coeff r (G y))) ≤ M*η :=
    Exchange.Lift.translate_bounded hp hc h ha (fun y => congrArg (coeff r) (hf y))
      hM (fun y => (coefficient hr).trans (hF y))
  have hh (j) (hj : j ≤ k) :
      |coeff j ((table hp S x).law F - (table hp S x).law G)| ≤ ((k:ℝ)+1)*(M*η) := by
    rw [map_sub,read_coeff,read_coeff,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M*η) ?_).trans ?_)
    · intro i hi
      rw [← map_sub]
      exact (coefficient ((mem_range_succ_iff.mp hi).trans hj)).trans (ht _ (by omega))
    rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hj) le_rfl)
      (mul_nonneg hM.le hη)
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine (sum_le_card_nsmul _ _ _ fun j hj => hh j (mem_range_succ_iff.mp hj)).trans_eq ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate
end
