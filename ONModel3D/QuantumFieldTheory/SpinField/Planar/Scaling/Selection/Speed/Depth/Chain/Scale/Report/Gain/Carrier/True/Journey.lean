module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The path of the large cell for one choice of the shifts. The short
moves come first, the moves by whole small cells pass complete cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The far ends of the large cell. -/
@[expose] def outerRim (n m : ℕ) (e : Fin 3 → Bool) : Site := rimEnd e (6*(((2*n+1)*(2*m+1) : ℕ):ℤ))

theorem soft_path (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (i : Choice m) (p : Site), 1 ≤ m → (∀ k, |p k| ≤ 3*n) →
      Soft ν ((2*n+1)*(2*m+1)) (60*((2*n+1)*(2*m+1))) C fun σ =>
        route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (first (Tree.combine n m))
            (fun k => bias i k + (2*m+1 : ℕ)*p k) σ -
          (route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (first (Tree.combine n m)) (bias i) σ +
            route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (fun k => first (Tree.combine n m) k + bias i k)
              (fun k => (2*m+1 : ℕ)*p k) σ) := by
  obtain ⟨C₁,hC₁,h₁⟩ := route_far hν (7*n+5) (31*n+30)
  obtain ⟨C₂,hC₂,h₂⟩ := soft_reorder hν (3*n+3) (31*n+30)
  refine ⟨fun k => C₁ k + C₂ k + C₁ k + C₁ k,fun k => by have := hC₁ k; have := hC₂ k; positivity,?_⟩
  intro m i p hm hp
  let s := 2*m+1
  let S := (2*n+1)*s
  let x := first (Tree.combine n m)
  let β := bias i
  let π : Site := fun k => (s:ℤ)*p k
  let t := outerRim n m i.1
  let T := rimEnd i.1 ((29*n+29)*s)
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hn₀ : (0:ℤ) ≤ n*s := by positivity
  have hSz : (S:ℤ) = 2*(n*s)+s := by simp only [S]; push_cast; ring
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have hx (k : Fin 3) : -(S:ℤ) ≤ x k ∧ x k ≤ 0 := by
    have h := near_first (Tree.combine n m) k
    rwa [width_combined] at h
  have hβ (k : Fin 3) : -(3*(s:ℤ)) ≤ β k ∧ β k ≤ 3*s := by
    have h₁ := near_first m k
    have h₂ := near_base i k
    simp only [β,bias]
    push_cast at h₁ h₂
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hsz]
  have hπ (k : Fin 3) : -(3*(n*s:ℤ)) ≤ π k ∧ π k ≤ 3*(n*s) := by
    have h := abs_le.mp (hp k)
    have h₁ := mul_le_mul_of_nonneg_left h.1 hs₀
    have h₂ := mul_le_mul_of_nonneg_left h.2 hs₀
    simp only [π]
    constructor <;> linarith only [h₁,h₂]
  have ho₁ : Out i.1 (7*n+5) (31*n+30) s t := fun k => by
    have htk : t k = if i.1 k then 6*(S:ℤ) else -(6*(S:ℤ)) := rfl
    rw [htk,hSz]
    push_cast
    split_ifs <;> constructor <;> linarith only [hs₀,hn₀]
  have ho₂ : Out i.1 (7*n+5) (31*n+30) s T := fun k => by
    simp only [T,rimEnd]
    push_cast
    split_ifs <;> constructor <;> linarith only [hs₀,hn₀]
  have ho₃ : Out i.1 (9*(3*n+3)) (31*n+30) s T := fun k => by
    simp only [T,rimEnd]
    push_cast
    split_ifs <;> constructor <;> linarith only [hs₀,hn₀]
  have ho₄ (j : Fin 3) : Out i.1 (9*(3*n+3)) (31*n+30) s (jump S j + T) := fun k => by
    have h : 0 ≤ jump S j k ∧ jump S j k ≤ S := by
      by_cases hk : k = j
      · subst k
        simp [jump]
      · simp [jump,hk]
    rw [hSz] at h
    simp only [T,rimEnd,Pi.add_apply]
    push_cast
    split_ifs <;> constructor <;> linarith only [hs₀,hn₀,h.1,h.2]
  have hB : (31*n+30)*s ≤ 60*S := by
    simp only [S]
    nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]
  have hA : (7*n+5)*s ≤ 60*S := by
    simp only [S]
    nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]
  have hst {y γ : Site} (hy : ∀ k, -(S:ℤ)-3*s ≤ y k ∧ y k ≤ 3*s)
      (hγ : ∀ k, -(S:ℤ)-3*s-3*(n*s) ≤ y k + γ k ∧ y k + γ k ≤ 3*s+3*(n*s)) (N : ℕ) (k : Fin 3) :
      |stage y γ N k| ≤ (7*n+5 : ℕ)*s ∧ |stage y γ N k + S| ≤ (7*n+5 : ℕ)*s := by
    have h₁ := hy k
    have h₂ := hγ k
    rw [hSz] at h₁ h₂ ⊢
    rw [abs_le,abs_le]
    simp only [stage]
    push_cast
    split_ifs <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs₀,hn₀]
  have a₁ := h₁ i.1 s S (60*S) t T x (fun k => β k + π k) (by omega) ho₁ ho₂ hB hA (hst (fun k => by
    have := hx k
    constructor <;> linarith only [this.1,this.2,hs₀]) fun k => by
    have := hx k
    have := hβ k
    have := hπ k
    constructor <;> linarith)
  have a₂ := h₁ i.1 s S (60*S) t T x β (by omega) ho₁ ho₂ hB hA (hst (fun k => by
    have := hx k
    constructor <;> linarith only [this.1,this.2,hs₀]) fun k => by
    have := hx k
    have := hβ k
    constructor <;> linarith)
  have a₃ := h₁ i.1 s S (60*S) t T (fun k => x k + β k) π (by omega) ho₁ ho₂ hB hA (hst (fun k => by
    have := hx k
    have := hβ k
    constructor <;> linarith) fun k => by
    have := hx k
    have := hβ k
    have := hπ k
    constructor <;> linarith)
  have hnear {y : Site} {a : ℤ} (hy : ∀ k, -a ≤ y k ∧ y k ≤ a) (ha : a ≤ 3*(n*s)+3*s) : Near (3*n+3) s y :=
    fun k => by
      have := hy k
      push_cast
      constructor <;> linarith only [this.1,this.2,ha]
  have a₄ := (h₂ i.1 s S T x β π (by omega) (by
      simp only [S]
      nlinarith only [Nat.zero_le (n*s),Nat.zero_le s])
    (hnear (a := S) (fun k => ⟨(hx k).1,(hx k).2.trans (Int.natCast_nonneg _)⟩)
      (by rw [hSz]; linarith only [hs₀,hn₀]))
    (hnear (a := 3*s) (fun k => hβ k) (by linarith only [hn₀]))
    (hnear (a := 3*(n*s)) (fun k => hπ k) (by linarith only [hs₀])) ho₃ ho₄).mono (R' := 60*S) (by
      simp only [S]
      nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]) fun k _ => le_rfl
  refine (((a₁.add a₄).sub a₂).sub a₃).congr fun σ => ?_
  change route i.1 t S x (fun k => β k + π k) σ - (route i.1 t S x β σ +
    route i.1 t S (fun k => x k + β k) π σ) = _
  ring

/-- The position before the whole moves in the direction j, in small cells. -/
@[expose] def before (n : ℕ) (p : Site) (j : Fin 3) : Site :=
  fun k => -(n:ℤ) + if k.val < j.val then p k else 0

theorem soft_whole (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (i : Choice m) (p : Site), 1 ≤ m → (∀ k, |p k| ≤ 3*n) →
      Soft ν ((2*n+1)*(2*m+1)) (60*((2*n+1)*(2*m+1))) C fun σ =>
        route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (fun k => first (Tree.combine n m) k + bias i k)
            (fun k => (2*m+1 : ℕ)*p k) σ - ∑ j, nabla ((2*n+1)*(2*m+1)) j (fun σ => signOf (p j)*
          ∑ u ∈ passed n (before n p j) j (p j), corner (2*m+1) i.1 (base i)
            (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ := by
  obtain ⟨C,hC,hx⟩ := whole_merge hν n (4*n)
  refine ⟨fun k => 3*C k,fun k => by have := hC k; positivity,fun m i p hm hp => ?_⟩
  let s := 2*m+1
  let S := (2*n+1)*s
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hn₀ : (0:ℤ) ≤ n*s := by positivity
  have hSz : (S:ℤ) = 2*(n*s)+s := by simp only [S]; push_cast; ring
  have hsz : 2*(m:ℤ)+1 = (s:ℤ) := by simp only [s]; push_cast; ring
  have ha (j k : Fin 3) : |before n p j k| ≤ (4*n : ℕ) := by
    have := abs_le.mp (hp k)
    rw [abs_le]
    simp only [before]
    push_cast
    split_ifs <;> constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg n)]
  have hp' (j : Fin 3) : |p j| ≤ (4*n : ℕ) := (hp j).trans (by push_cast; linarith only [(Int.natCast_nonneg n)])
  have hb (k : Fin 3) : -(2*(s:ℤ)) ≤ base i k ∧ base i k ≤ 2*s := near_base i k
  have hstage (j : Fin 3) : stage (fun k => first (Tree.combine n m) k + bias i k) (fun k => (s:ℤ)*p k) j.val =
      fun k => base i k + s*before n p j k := by
    funext k
    simp only [stage,first_combine,bias,before,← hsz]
    split_ifs <;> push_cast <;> ring
  let X (j : Fin 3) (σ : Ω) : ℝ := lane i.1 (outerRim n m i.1) S j (fun k => base i k + s*before n p j k)
      (s*p j) σ - signOf (p j)*∑ u ∈ passed n (before n p j) j (p j), corner s i.1 (base i)
        (StatisticalMechanics.shift (node s 0 u) σ)
  have ht (j : Fin 3) : Tame ν.toMeasure C (X j) := by
    have h := hx m (6*(2*n+1)) i.1 (base i) (before n p j) j (p j) hm (ha j) (hp' j) hb (by omega) (by omega)
    have hq : rimEnd i.1 (((6*(2*n+1) : ℕ):ℤ)*(2*m+1 : ℕ)) = outerRim n m i.1 := by
      unfold outerRim
      congr 1
      push_cast
      ring
    rwa [hq] at h
  have hmul {c N : ℤ} (hc : |c| ≤ N) : |(s:ℤ)*c| ≤ N*s := by
    rw [abs_mul,Nat.abs_cast,mul_comm]
    exact mul_le_mul_of_nonneg_right hc hs₀
  have hsup (j : Fin 3) : Supported (60*S) (X j) := by
    have hpos (k : Fin 3) : |(s:ℤ)*before n p j k| ≤ 4*(n*s) := by
      have := hmul (ha j k)
      push_cast at this
      linarith only [this]
    refine (supported_lane (fun k => ?_) (fun k => ?_) (fun k => ?_) ?_).sub
      (Supported.mul (Supported.sum _ fun u hu => supported_shift (R := 4*s) (V := (10*n+1)*s) ?_
        (fun k => ?_) ?_) _)
    · unfold outerRim
      rw [rim_abs _ (by positivity),Nat.cast_mul 60 S]
      have h₀ : (0:ℤ) ≤ S := Int.natCast_nonneg _
      change 6*(S:ℤ) ≤ _
      push_cast
      linarith only [h₀]
    · have h₁ := hb k
      have h₂ := abs_le.mp (hpos k)
      rw [Nat.cast_mul 60 S,hSz,abs_le]
      push_cast
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs₀,hn₀]
    · have h₁ := hb k
      have h₂ := abs_le.mp (hpos k)
      rw [Nat.cast_mul 60 S,hSz,abs_le]
      push_cast
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs₀,hn₀]
    · have h₁ := hb j
      have h₂ := abs_le.mp (hpos j)
      have h₃ := abs_le.mp (hmul (hp j))
      rw [Nat.cast_mul 60 S,hSz,abs_le]
      push_cast
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hs₀,hn₀]
    · have hc : corner s i.1 (base i) = wedge i.1 (base i) (fun k => base i k + s) (reach s i.1 (base i)) :=
        funext (corner_wedge s i.1 (base i))
      rw [hc]
      refine supported_wedge fun k => ?_
      have h₁ := hb k
      simp only [reach]
      push_cast
      split_ifs <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁.1,h₁.2,hs₀]
    · have := hmul (passed_size (ha j) (hp' j) hu k)
      simp only [node,Pi.zero_apply,zero_add]
      push_cast at this ⊢
      linarith only [this]
    · simp only [S]
      nlinarith only [Nat.zero_le (n*s),Nat.zero_le s]
  have h := Soft.sum (ν := ν) (S := S) (R := 60*S) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC (by simp)
    fun j _ => Soft.one (S := S) (hsup j) (ht j) hC j
  refine h.congr fun σ => ?_
  unfold route
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul,hstage]
  simp only [X,nabla]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
