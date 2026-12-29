module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close

/-! Pairing equal idle labels recovers the weighted doubled panel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix Finset
open Recovery.Plane.Balance (reflected)
open Recovery.Plane.Balance.Heat.Board
open scoped Kronecker

variable {I J K P R : Type}
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype P] [Fintype R]

/-- Summing the common idle labels gives the two collars and the active channel. -/
theorem half_close (A : I × K → Matrix J J ℝ) (cap : R → Matrix J J ℝ)
    (link : Matrix (J × J) (J × J) ℝ) (b k : ℕ) (e : P ≃ (Fin b → I)) (w : Matrix P P ℝ)
    (hcap : reflected cap = link) :
    ∑ i, ∑ j, w i j • (∑ t : Idle I K R b k,
      half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,t)) = panel A link b k e w := by
  have hpair (i j : P) :
      (∑ t : Idle I K R b k, half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,t)) =
        link * (reflected A)^k * Time.channel (Time.slab A b) (e i) (e j) *
          (reflected A)^k * linkᵀ := by
    rw [← hcap, ← Time.reflected_interval A k]
    let c (u : R) := cap u ⊗ₖ cap u
    let g (v : Fin k → I × K) := Time.interval A k v ⊗ₖ Time.interval A k v
    let a (w : Fin b → K) := Time.panel (Time.slab A b) (e i) w ⊗ₖ
      Time.panel (Time.slab A b) (e j) w
    change _ = (∑ u,c u) * (∑ v,g v) * (∑ w,a w) * (∑ v,g v) * (∑ u,c u)ᵀ
    rw [transpose_sum]
    calc
      _ = ∑ u, ∑ v, ∑ w, ∑ v', ∑ u', c u * g v * a w * g v' * (c u')ᵀ := by
        simp only [half,c,g,a,Fintype.sum_prod_type,mul_kronecker_mul,kroneckerMap_transpose]
      _ = _ := by simp only [← Matrix.mul_sum,← Matrix.sum_mul]
  simp only [hpair,panel,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

/-- The idle contraction is the identity on the idle labels in the full weight. -/
theorem close_weight (A : I × K → Matrix J J ℝ) (cap : R → Matrix J J ℝ)
    (link : Matrix (J × J) (J × J) ℝ) (b k : ℕ) (e : P ≃ (Fin b → I)) (w : Matrix P P ℝ)
    [DecidableEq (Idle I K R b k)] (hcap : reflected cap = link) :
    ∑ p, ∑ q, (w ⊗ₖ (1 : Matrix (Idle I K R b k) (Idle I K R b k) ℝ)) p q •
      (half A cap b k e p ⊗ₖ half A cap b k e q) = panel A link b k e w := by
  let W := w ⊗ₖ (1 : Matrix (Idle I K R b k) (Idle I K R b k) ℝ)
  have hsingle (i j : P) (t : Idle I K R b k) :
      ∑ u : Idle I K R b k, W (i,t) (j,u) • (half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,u)) =
        w i j • (half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,t)) := by
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · simp only [W,kronecker_apply,one_apply_eq,mul_one]
    · intro u _ hu
      simp only [W,kronecker_apply,Matrix.one_apply_ne' hu,mul_zero,zero_smul]
  calc
    _ = ∑ i : P, ∑ t : Idle I K R b k, ∑ j : P,
        w i j • (half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,t)) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun j _ => hsingle i j t
    _ = ∑ i, ∑ j, w i j • (∑ t : Idle I K R b k,
        half A cap b k e (i,t) ⊗ₖ half A cap b k e (j,t)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.smul_sum.symm
    _ = _ := half_close A cap link b k e w hcap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
