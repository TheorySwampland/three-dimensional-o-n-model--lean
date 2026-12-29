module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Quadratic

/-! Signed local Wick charges. A price assigns a factor
to each occurrence, with no injectivity requirement. Multiplying
charges on two separated sets combines their prices without any
additional short edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

def kernel (ν : Collision.State) (z : ℝ) (x y : Site) :=
  z*z*twoPoint ν (x-y)

def Apart (ν : Collision.State) (z D : ℝ) (S T : Set Site) :=
  ∀ x ∈ S, ∀ y ∈ T, kernel ν z x y ≤ D

theorem kernel_symm (h : Active ν) (z : ℝ) (x y : Site) :
    kernel ν z x y = kernel ν z y x := by
  rw [kernel,kernel,← neg_sub x y,h.twoPoint_neg]

def Price (ν : Collision.State) (z D : ℝ) (S : Set Site) (P : XY.Charge Site) (n : ℕ)
    (B : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Bool) (x : I → Site) (w : I → ℝ),
    Fintype.card I = n ∧ charge q x = P ∧ (∀ i, x i ∈ S) ∧
    (∀ i, 1 ≤ w i) ∧ (∀ i j, q i ≠ q j → kernel ν z (x i) (x j) ≤ D * (w i * w j)) ∧
    ∏ i, w i ≤ B

def rate (n : ℕ) (D : ℝ) := (n.factorial : ℝ)*D^n

theorem Price.bound (h : Price ν z D S P n B) (hν : Active ν) (hz : 0 ≤ z) (hd : 1 ≤ D) :
    z^n * corr ν P ≤ rate n D * B := by
  obtain ⟨I,hI,q,x,w,rfl,rfl,_,hw,hh,hB⟩ := h
  have hd' := zero_le_one.trans hd
  have hp (i) := zero_le_one.trans (hw i)
  have h₁ := Matching.bound hν q x (a := fun i => D*w i)
    (fun i => mul_nonneg hd' (hp i)) hz (fun i j hij => (hh i j hij).trans ?_)
  · rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  exact (le_mul_of_one_le_left (mul_nonneg hd' (mul_nonneg (hp i) (hp j))) hd).trans_eq
    (by ring)

theorem Price.inv (h : Price ν z D S P n B) : Price ν z D S P⁻¹ n B := by
  obtain ⟨I,hI,q,x,w,rfl,rfl,hs,hw,hh,hB⟩ := h
  refine ⟨I,hI,fun i => !(q i),x,w,rfl,?_,hs,hw,fun i j h => hh i j
    (fun he => h (congrArg Bool.not he)),hB⟩
  rw [charge,charge,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases q i <;> simp

theorem Price.mul (h : Price ν z D S P n B) (g : Price ν z D T Q m C)
    (hν : Active ν) (hd : 1 ≤ D) (hs : Apart ν z D S T) :
    Price ν z D (S ∪ T) (P*Q) (n+m) (B*C) := by
  obtain ⟨I,hI,q,x,w,rfl,rfl,hx,hw,hh,hB⟩ := h
  obtain ⟨J,hJ,p,y,a,rfl,rfl,hy,ha,hp,hC⟩ := g
  have hd' := zero_le_one.trans hd
  refine ⟨I ⊕ J,inferInstance,Sum.elim q p,Sum.elim x y,Sum.elim w a,Fintype.card_sum,?_,
    ?_,?_,?_,?_⟩
  · rw [charge,Fintype.prod_sum_type]
    rfl
  · rintro (i|j)
    · exact Or.inl (hx i)
    exact Or.inr (hy j)
  · rintro (i|j)
    · exact hw i
    exact ha j
  · rintro (i|j) (k|l) h
    · exact hh i k h
    · exact (hs _ (hx i) _ (hy l)).trans
        (le_mul_of_one_le_right hd' (one_le_mul_of_one_le_of_one_le (hw i) (ha l)))
    · rw [kernel_symm hν]
      exact (hs _ (hx k) _ (hy j)).trans
        (le_mul_of_one_le_right hd' (one_le_mul_of_one_le_of_one_le (ha j) (hw k)))
    exact hp j l h
  rw [Fintype.prod_sum_type]
  exact mul_le_mul hB hC (Finset.prod_nonneg fun j _ => zero_le_one.trans (ha j))
    ((Finset.prod_nonneg fun i _ => zero_le_one.trans (hw i)).trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
