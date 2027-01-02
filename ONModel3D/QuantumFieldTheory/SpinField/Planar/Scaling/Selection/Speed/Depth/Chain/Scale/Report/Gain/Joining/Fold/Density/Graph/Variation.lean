module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the number of differentiated factors to the length budget of each summand. The absolute signed weight is paid once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {α β : Type} {P : Cut.Program α β} {u v : Cut.Slot α β → Direction}
    {n k : ℕ} {K η V Λ H a : ℝ}

theorem count (h : P.Budget n V) (i : P.I) :
    ((univ : Finset (Fin (P.factors i).toList.length)).card : ℝ) ≤ (2:ℝ)^(n+1) := by
  have hc : (univ : Finset (Fin (P.factors i).toList.length)).card ≤ n+1 := by
    refine le_trans ?_ (Nat.succ_le_succ (h.count i))
    rw [Nat.succ_eq_add_one,← P.size_eq]
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (sum_le_sum (s := univ) (f := fun _ => 1) (g := fun j => Cut.length (P.item i j))
        (fun j _ => by cases P.item i j <;> simp [Cut.length]))
  exact (Nat.cast_le.mpr hc).trans (by exact_mod_cast Nat.lt_two_pow_self.le)

theorem term_bound (h : P.Budget n V) (hK : 1 ≤ K) (he : 0 ≤ η)
    (hu : ∀ i, ∀ z ∈ P.factors i, testNorm k a (u z) ≤ K^Cut.length z ∧
      testNorm k a (v z) ≤ η*K^Cut.length z)
    (i : P.I) :
    testNorm k a (∑ j, v (P.item i j) * ∏ l ∈ univ.erase j, u (P.item i l)) ≤
      η*(2*K)^(n+1) := by
  have h₀ := zero_le_one.trans hK
  have h₁ : testNorm k a 1 ≤ 1 := by simp [testNorm]
  let b := fun j => K^Cut.length (P.item i j)
  have h₂ (j) := hu i _ (P.item_mem i j)
  have h₃ : (∏ j, b j) ≤ K^(n+1) := by
    unfold b
    rw [prod_pow_eq_pow_sum,P.size_eq]
    exact pow_le_pow_right₀ hK (Nat.succ_le_succ (h.count i))
  refine (map_sum_le_sum _ _ _).trans ((sum_le_sum (g := fun _ => η*K^(n+1)) ?_).trans ?_)
  · intro j hj
    have hh := WordJet.prod_le h₁ (univ.erase j) (fun l => u (P.item i l))
      (B := b) fun l _ => (h₂ l).1
    refine (map_mul_le_mul _ _ _).trans ((mul_le_mul (h₂ j).2 hh (apply_nonneg ..)
      (mul_nonneg he (pow_nonneg h₀ _))).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_prod_erase _ b hj).le.trans h₃) he
  rw [sum_const,nsmul_eq_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right (count h i) (mul_nonneg he (pow_nonneg h₀ _))).trans_eq
    (by ring)

theorem terms_bound (h : P.Paid Λ (2*K) H) (hK : 1 ≤ K) (he : 0 ≤ η)
    (hu : ∀ i, ∀ z ∈ P.factors i, testNorm k a (u z) ≤ K^Cut.length z ∧
      testNorm k a (v z) ≤ η*K^Cut.length z) :
    testNorm k a (terms P u v) ≤ η*exp (H*Λ) := by
  obtain ⟨n,V,hb,hv⟩ := h
  have h₀ := zero_le_one.trans hK
  have hh := Cut.Program.sum_bound (N := testNorm k a) (c := C) hb
    (fun x => by simp [testNorm]) (by positivity : 0 ≤ η*(2*K)^(n+1))
    (term_bound hb hK he hu)
  rw [mul_left_comm V η] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hv he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
