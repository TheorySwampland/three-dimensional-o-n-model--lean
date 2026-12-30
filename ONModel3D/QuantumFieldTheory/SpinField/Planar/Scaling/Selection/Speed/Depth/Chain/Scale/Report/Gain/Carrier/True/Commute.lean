module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Carriage
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For one choice of the shifts, the potentials of a large cell differ
from the sums of those of small cells by moves by whole small cells and
by translation differences with moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem supported_shift {R V R' : ℕ} {X : Ω → ℝ} (h : Supported R X) {v : Site} (hv : ∀ k, |v k| ≤ V)
    (hR : R + V ≤ R') : Supported R' fun σ => X (StatisticalMechanics.shift v σ) := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨h.measurable.comp (continuous_shift v).measurable,⟨B,fun σ => hB _⟩,
    fun σ τ hx => h.depends fun x hh => hx _ ((box_mem_iff _ _).mpr fun k => ?_)⟩
  have h₁ := (box_mem_iff _ _).mp hh k
  have h₂ := abs_le.mp (hv k)
  rw [Pi.add_apply]
  omega

theorem supported_lane {e : Fin 3 → Bool} {t x : Site} {S R : ℕ} {j : Fin 3} {c : ℤ}
    (ht : ∀ k, |t k| ≤ R) (hx : ∀ k, |x k| ≤ R) (hx' : ∀ k, |x k + S| ≤ R) (hc : |x j + c| ≤ R) :
    Supported R (lane e t S j x c) := by
  refine supported_wedge fun k => ⟨abs_le.mp (hx k),?_,abs_le.mp (ht k)⟩
  by_cases hk : k = j
  · rw [hk,update_self]
    exact abs_le.mp hc
  · rw [update_of_ne hk]
    exact abs_le.mp (hx' k)

theorem rim_abs (e : Fin 3 → Bool) {Q : ℤ} (hQ : 0 ≤ Q) (k : Fin 3) : |rimEnd e Q k| = Q := by
  simp only [rimEnd]
  split_ifs
  · exact abs_of_nonneg hQ
  · rw [abs_neg,abs_of_nonneg hQ]

/-- The far ends of a path can be moved. -/
theorem route_far (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s S R : ℕ) (t t' x β : Site), 2 ≤ s → Out e A B s t → Out e A B s t' →
      B*s ≤ R → A*s ≤ R → (∀ n k, |stage x β n k| ≤ A*s ∧ |stage x β n k + S| ≤ A*s) →
      Soft ν S R C fun σ => route e t S x β σ - route e t' S x β σ := by
  obtain ⟨C,hC,hx⟩ := tame_out hν A B
  refine ⟨fun k => 3*C k,fun k => by have := hC k; positivity,?_⟩
  intro e s S R t t' x β hs ht ht' hB hA hst
  have hend (j k : Fin 3) : |update (fun k => stage x β j.val k + S) j (stage x β j.val j + β j) k| ≤ A*s := by
    by_cases hk : k = j
    · have h := (hst (j.val+1) j).1
      rw [stage_succ,update_self] at h
      rwa [hk,update_self]
    · rw [update_of_ne hk]
      exact (hst j.val k).2
  have hA' : (A:ℤ)*s ≤ R := by exact_mod_cast hA
  have hB' : (B:ℤ)*s ≤ R := by exact_mod_cast hB
  have hout {t : Site} (ht : Out e A B s t) (k : Fin 3) : |t k| ≤ R := by
    have h := ht k
    have h₀ : (0:ℤ) ≤ (A+1)*s := by positivity
    rw [abs_le]
    split_ifs at h <;> constructor <;> linarith only [h.1,h.2,hB',h₀]
  have hsup {t : Site} (ht : Out e A B s t) (j : Fin 3) : Supported R (lane e t S j (stage x β j.val) (β j)) :=
    supported_lane (hout ht) (fun k => (hst j.val k).1.trans hA') (fun k => (hst j.val k).2.trans hA') (by
      have h := hend j j
      rw [update_self] at h
      exact h.trans hA')
  have h := Soft.sum (ν := ν) (S := S) (R := R) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC (by simp)
    fun j _ => Soft.one (S := S) ((hsup ht j).sub (hsup ht' j)) (hx e s (stage x β j.val) _ t t' hs
      (fun k => abs_le.mp (hst j.val k).1) (fun k => abs_le.mp (hend j k)) ht ht') hC j
  refine h.congr fun σ => ?_
  unfold route
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul]
  unfold nabla
  ring

/-- Turns of the large cell. -/
theorem soft_turn (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (e : Fin 3 → Bool), 1 ≤ m → Soft ν ((2*n+1)*(2*m+1)) (8*((2*n+1)*(2*m+1))) C fun σ =>
      ∑ j, nabla ((2*n+1)*(2*m+1)) j (fun σ => turnGen (Tree.combine n m) e j σ - ∑ u ∈ front n j,
        turnGen m e j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ := by
  obtain ⟨C,hC,hx⟩ := turn_merge hν n
  refine ⟨fun k => 3*C k,fun k => by have := hC k; positivity,fun m e hm => ?_⟩
  have hsup (L : ℕ) (j : Fin 3) : Supported (6*(2*L+1)) (turnGen L e j) := by
    unfold turnGen
    split_ifs
    · exact Supported.zero _
    · have hr := rim_abs (ori e j.val) (Q := 6*(2*L+1)) (by positivity)
      have hf (k : Fin 3) := near_first L k
      push_cast at hf
      refine supported_plate (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
      · have := abs_le.mp (hr k).le
        push_cast
        exact this
      · have := hf k
        push_cast
        constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]
      · have := hf k
        push_cast
        constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]
      · push_cast
        constructor <;> linarith only [(Int.natCast_nonneg L)]
      · push_cast
        constructor <;> linarith only [(Int.natCast_nonneg L)]
      · have := hf j
        push_cast
        constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg L)]
  let s := 2*m+1
  let S := (2*n+1)*s
  have hs (j : Fin 3) : Supported (8*S) fun σ => turnGen (Tree.combine n m) e j σ - ∑ u ∈ front n j,
      turnGen m e j (StatisticalMechanics.shift (node s 0 u) σ) := by
    refine ((hsup _ j).mono ?_).sub (Supported.sum _ fun u hu => supported_shift (V := n*s) (hsup m j)
      (fun k => ?_) ?_)
    · rw [width_combined]
      exact Nat.mul_le_mul_right _ (by norm_num)
    · have := front_size hu k
      simp only [node,Pi.zero_apply,zero_add,abs_mul,Nat.abs_cast]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg _)
    · change 6*s + n*s ≤ 8*((2*n+1)*s)
      nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]
  have h := Soft.sum (ν := ν) (S := S) (R := 8*S) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC (by simp)
    fun j _ => Soft.one (S := S) (hs j) (hx m e j hm) hC j
  exact h.congr fun σ => sum_congr rfl fun j _ => (one_mul _).symm

/-- Short moves of the large cell. -/
theorem soft_short (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (i : Choice m), 1 ≤ m → Soft ν ((2*n+1)*(2*m+1)) (8*((2*n+1)*(2*m+1))) C fun σ =>
      ∑ j, nabla ((2*n+1)*(2*m+1)) j (fun σ => shortLeg n m i j σ - ∑ u ∈ front n j,
        legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ := by
  obtain ⟨C,hC,hx⟩ := leg_merge hν n
  refine ⟨fun k => 3*C k,fun k => by have := hC k; positivity,fun m i hm => ?_⟩
  let s := 2*m+1
  let S := (2*n+1)*s
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hn₀ : (0:ℤ) ≤ n*s := by positivity
  have hSz : (S:ℤ) = 2*(n*s)+s := by simp only [S]; push_cast; ring
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have hnear (j k : Fin 3) : |stage (first m) (bias i) j.val k| ≤ 2*(s:ℤ) := abs_le.mpr (near_stage i j.val k)
  have hend (j : Fin 3) : stage (first m) (bias i) j.val j + bias i j = base i j := by
    simp only [stage_self,bias]
    ring
  have hleg (j : Fin 3) : Supported (6*s) (legGen m i j) := by
    refine supported_lane (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_
    · rw [rim_abs _ (by positivity)]
      push_cast
      exact le_rfl
    · have := hnear j k
      push_cast at this ⊢
      linarith only [this,hs₀,hsz]
    · have := abs_le.mp (hnear j k)
      rw [abs_le]
      push_cast at this ⊢
      constructor <;> linarith only [this.1,this.2,hs₀,hsz]
    · rw [hend,abs_le]
      have := near_base i j
      push_cast at this ⊢
      constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have hshort (j : Fin 3) : Supported (8*S) (shortLeg n m i j) := by
    have hst (k : Fin 3) : stage (first (Tree.combine n m)) (bias i) j.val k =
        stage (first m) (bias i) j.val k - n*s := by
      simp only [first_combine,stage]
      split_ifs <;> ring
    refine supported_lane (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_
    · rw [rim_abs _ (by positivity),Nat.cast_mul 8 S]
      have h₀ : (0:ℤ) ≤ S := Int.natCast_nonneg _
      change 6*(S:ℤ) ≤ _
      push_cast
      linarith only [h₀]
    · have := abs_le.mp (hnear j k)
      rw [hst,abs_le,Nat.cast_mul,hSz]
      push_cast
      constructor <;> linarith only [this.1,this.2,hs₀,hn₀]
    · have := abs_le.mp (hnear j k)
      rw [hst,abs_le,Nat.cast_mul 8,hSz]
      push_cast
      constructor <;> nlinarith only [this.1,this.2,hs₀,hn₀,hsz]
    · have := near_base i j
      have h₁ : stage (first (Tree.combine n m)) (bias i) j.val j + bias i j = base i j - n*s := by
        rw [hst,← hend]
        ring
      rw [h₁,abs_le,Nat.cast_mul,hSz]
      push_cast at this ⊢
      constructor <;> linarith only [this.1,this.2,hs₀,hn₀,hsz]
  have hs (j : Fin 3) : Supported (8*S) fun σ => shortLeg n m i j σ - ∑ u ∈ front n j,
      legGen m i j (StatisticalMechanics.shift (node s 0 u) σ) := by
    refine (hshort j).sub (Supported.sum _ fun u hu => supported_shift (V := n*s) (hleg j) (fun k => ?_) ?_)
    · have := front_size hu k
      simp only [node,Pi.zero_apply,zero_add,abs_mul,Nat.abs_cast]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg _)
    · change 6*s + n*s ≤ 8*((2*n+1)*s)
      nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]
  have h := Soft.sum (ν := ν) (S := S) (R := 8*S) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC (by simp)
    fun j _ => Soft.one (S := S) (hs j) (hx m i j hm) hC j
  exact h.congr fun σ => sum_congr rfl fun j _ => (one_mul _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
