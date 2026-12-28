module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Wick
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Ordinary pairing with one reserved positive leg or two legs
at a prescribed positive center. The price for the second alternative
depends only on the center and the sampling block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Bridge.Arm

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {D : Finset Site} {P : Site → V} {H f A : ℝ} {k : ℕ} {X : List V}

theorem single (hH : 0 ≤ H) (hf : 0 ≤ f) (hk : X.length = k+1)
    (hm : ∀ x ∈ X, R.moment x 1 ≤ f)
    (hp : ∀ x ∈ X, sample R D P 1 (evaluation x) ≤ H) :
    sample R D P k (labels X) ≤ ((k+2).factorial : ℝ) * H^k * f := by
  cases X with
  | nil => simp at hk
  | cons z X =>
    have he : X.length = k := Nat.succ.inj hk
    have h₀ : f * sample R D P (0+1) (labels [z]) ≤ H * f := by
      rw [labels_cons,labels_nil,mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_right (hp z List.mem_cons_self) hf
    have h₁ : sample R D P 0 (labels [z]) ≤ f := by
      rw [sample_zero,labels_cons,labels_nil,mul_one,← pow_one (evaluation z)]
      exact hm z List.mem_cons_self
    have h := (wick R hH hf hf rfl h₀ h₁ X
      (fun y hy => hm _ (List.mem_cons_of_mem _ hy))
      (fun y hy => hp _ (List.mem_cons_of_mem _ hy))).2
    have hz : labels (X ++ [z]) = labels (z :: X) :=
      (List.perm_append_comm.map evaluation).prod_eq
    rw [Nat.zero_add,he,hz] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _))) (pow_nonneg hH _)) hf)

theorem reserve (hH : 0 ≤ H) (hf : 0 ≤ f) (hA : 0 ≤ A) (hk : X.length = k+1)
    (hm : ∀ x ∈ X, R.moment x 1 ≤ f)
    (hp : ∀ x ∈ X, sample R D P 1 (evaluation x) ≤ H)
    {z : V} (hz : z ∈ X)
    (ha : sample R D P 1 (evaluation z ^ 2) ≤ A)
    (hb : f * sample R D P 2 (evaluation z ^ 2) ≤ H * A) :
    sample R D P (k+1) (labels X * evaluation z) ≤ ((k+2).factorial : ℝ) * H^k * A := by
  obtain ⟨L,T,rfl⟩ := List.append_of_mem hz
  have he : (L ++ T).length = k := by
    simp only [List.length_append,List.length_cons] at hk ⊢
    omega
  have hsub {y} (hy : y ∈ L ++ T) : y ∈ L ++ z :: T := by
    simp only [List.mem_append,List.mem_cons] at hy ⊢
    tauto
  have hw : labels [z,z] = evaluation z ^ 2 := by simp [sq]
  rw [← hw] at ha hb
  have h := (wick R (b := 1) hH hf hA rfl hb ha (L ++ T)
    (fun y hy => hm y (hsub hy)) (fun y hy => hp y (hsub hy))).2
  have hz' : labels (L ++ T ++ [z,z]) = labels (L ++ z :: T) * evaluation z := by
    simp only [labels,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
    ac_rfl
  rw [he,Nat.add_comm 1 k,hz'] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
