module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Merge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A move by whole small cells is a signed sum of corner combinations of
small cells, up to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The cells passed by a move of p cells in the direction j from a. -/
@[expose] def passed (n : ℕ) (a : Site) (j : Fin 3) (p : ℤ) : Finset Site :=
  cells (update a j (min (a j) (a j + p))) (update (fun k => a k + 2*n) j (max (a j) (a j + p) - 1))

@[expose] def signOf (p : ℤ) : ℝ := if 0 ≤ p then 1 else -1

theorem lane_whole (e : Fin 3 → Bool) (t y a : Site) (n s : ℕ) (j : Fin 3) (p : ℤ) (σ : Ω) :
    lane e t ((2*n+1)*s) j (fun k => y k + s*a k) (s*p) σ = signOf p*∑ u ∈ passed n a j p,
      wedge e y (fun k => y k + s) (seenFrom t s u) (StatisticalMechanics.shift (node s 0 u) σ) := by
  let φ : Fin 3 → ℤ → ℤ := fun k v => y k + s*v
  let α := update a j (min (a j) (a j + p))
  let β := update (fun k => a k + 2*n) j (max (a j) (a j + p) - 1)
  have hαβ (k : Fin 3) : α k ≤ β k + 1 := by
    by_cases hk : k = j
    · simp only [α,β,hk,update_self]
      omega
    · simp only [α,β,update_of_ne hk]
      omega
  have h := wedge_cells e φ t hαβ σ
  have hcell (u : Site) : wedge e y (fun k => y k + s) (seenFrom t s u) (StatisticalMechanics.shift (node s 0 u) σ) =
      wedge e (fun k => φ k (u k)) (fun k => φ k (u k + 1)) t σ := by
    rw [wedge_shift]
    have ht : node s 0 u + seenFrom t s u = t := funext fun k => by simp [node,seenFrom]
    rw [ht]
    refine congrFun (congrArg₂ (fun l r => wedge e l r t) (funext fun k => ?_) (funext fun k => ?_)) σ
    · simp only [φ,Pi.add_apply,node,Pi.zero_apply]
      ring
    · simp only [φ,Pi.add_apply,node,Pi.zero_apply]
      ring
  simp only [hcell]
  change _ = signOf p*∑ u ∈ cells α β, _
  rw [h]
  unfold lane signOf
  by_cases hp : 0 ≤ p
  · rw [ite_eq_left hp,one_mul]
    refine congrFun (congrArg₂ (fun l r => wedge e l r t) (funext fun k => ?_) (funext fun k => ?_)) σ
    · by_cases hk : k = j
      · subst k
        simp only [φ,α,update_self,min_eq_left (show a j ≤ a j + p by omega)]
      · simp only [φ,α,update_of_ne hk]
    · by_cases hk : k = j
      · subst k
        simp only [φ,β,update_self,max_eq_right (show a j ≤ a j + p by omega)]
        ring
      · simp only [φ,β,update_of_ne hk]
        push_cast
        ring
  · rw [ite_eq_right hp,neg_one_mul,wedge_flip e _ _ t j]
    refine congrArg Neg.neg (congrFun (congrArg₂ (fun l r => wedge e l r t) (funext fun k => ?_)
      (funext fun k => ?_)) σ)
    · by_cases hk : k = j
      · subst k
        simp only [φ,α,update_self,min_eq_right (show a j + p ≤ a j by omega)]
        ring
      · simp only [φ,α,update_of_ne hk]
    · by_cases hk : k = j
      · subst k
        simp only [φ,β,update_self,max_eq_left (show a j + p ≤ a j by omega)]
        ring
      · simp only [φ,β,update_of_ne hk]
        push_cast
        ring

theorem abs_signOf (p : ℤ) : |signOf p| = 1 := by
  unfold signOf
  split_ifs <;> norm_num

theorem passed_size {n : ℕ} {a : Site} {j : Fin 3} {p : ℤ} {N : ℤ} (ha : ∀ k, |a k| ≤ N)
    (hp : |p| ≤ N) {u : Site} (hu : u ∈ passed n a j p) (k : Fin 3) : |u k| ≤ 2*N+2*n+1 := by
  have h := mem_cells.mp hu k
  have h₁ := abs_le.mp (ha k)
  have h₂ := abs_le.mp hp
  rw [abs_le]
  by_cases hk : k = j
  · rw [hk,update_self,update_self] at h
    rw [hk] at h₁ ⊢
    omega
  · rw [update_of_ne hk,update_of_ne hk] at h
    omega

/-- The far ends of the large cell are admissible from every passed cell. -/
theorem whole_merge (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (N : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m Q : ℕ) (e : Fin 3 → Bool) (y a : Site) (j : Fin 3) (p : ℤ), 1 ≤ m → (∀ k, |a k| ≤ N) → |p| ≤ N →
      (∀ k, -(2*((2*m+1 : ℕ):ℤ)) ≤ y k ∧ y k ≤ 2*((2*m+1 : ℕ):ℤ)) → 2*N+2*n+5 ≤ Q → Q ≤ 6*(N+2*n+1) →
      Tame ν.toMeasure C fun σ => lane e (rimEnd e (Q*(2*m+1 : ℕ))) ((2*n+1)*(2*m+1)) j
        (fun k => y k + (2*m+1 : ℕ)*a k) ((2*m+1 : ℕ)*p) σ - signOf p*∑ u ∈ passed n a j p,
          corner (2*m+1) e y (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) := by
  obtain ⟨C,hC,hx⟩ := tame_beyond hν (8*N+14*n+20)
  let W := (4*(N:ℝ)+4*n+3)^3
  refine ⟨fun k => W*C k,fun k => mul_nonneg (by positivity) (hC k),?_⟩
  intro m Q e y a j p hm ha hp hy hQ hQ'
  let s := 2*m+1
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hsz : (s:ℤ) = 2*m+1 := by simp only [s]; push_cast; ring
  have hcount : ∑ _u ∈ passed n a j p, |signOf p| ≤ W := by
    rw [abs_signOf,sum_const,nsmul_eq_mul,mul_one]
    have h : (passed n a j p).card ≤ (box (2*N+2*n+1)).card := card_le_card fun u hu => by
      refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun k => ?_
      have := abs_le.mp (passed_size ha hp hu k)
      push_cast
      exact this
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card] at h
    have h₁ : ((passed n a j p).card:ℝ) ≤ ((2*(2*N+2*n+1)+1)^3 : ℕ) := by exact_mod_cast h
    refine h₁.trans_eq ?_
    simp only [W]
    push_cast
    ring
  have hs := Tame.sum (μ := ν.toMeasure) (passed n a j p) (w := fun _ => signOf p) hC hcount fun u hu =>
    (hx e y (fun k => y k + s) (seenFrom (rimEnd e (Q*(s:ℕ))) s u) (reach s e y) s ((8*N+14*n+20)*s)
      (by omega) le_rfl (fun k => by
        have h₁ := hy k
        have h₂ := abs_le.mp (passed_size ha hp hu k)
        have h₃ : (s:ℤ)*u k ≤ s*(2*N+2*n+1) := mul_le_mul_of_nonneg_left h₂.2 hs₀
        have h₄ : (s:ℤ)*-(2*N+2*n+1) ≤ s*u k := mul_le_mul_of_nonneg_left h₂.1 hs₀
        have h₅ : (2*(N:ℤ)+2*n+5)*s ≤ Q*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) hs₀
        have h₆ : (Q:ℤ)*s ≤ 6*(N+2*n+1)*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ') hs₀
        have h₇ : (0:ℤ) ≤ N*s := by positivity
        have h₈ : (0:ℤ) ≤ n*s := by positivity
        dsimp only
        refine ⟨by omega,?_⟩
        simp only [seenFrom,rimEnd]
        push_cast at h₁ ⊢
        split_ifs <;> constructor <;> linarith only [h₁.1,h₁.2,h₃,h₄,h₅,h₆,h₇,h₈,hs₀,hsz])
      fun k => by
        have h₇ : (0:ℤ) ≤ N*s := by positivity
        have h₈ : (0:ℤ) ≤ n*s := by positivity
        dsimp only
        refine ⟨by omega,?_⟩
        simp only [reach]
        push_cast
        split_ifs <;> constructor <;> linarith only [h₇,h₈,hs₀]).comp (shift_preserving hν (node s 0 u))
  convert hs using 2 with σ
  rw [lane_whole,← mul_sub,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun u _ => by rw [corner_wedge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
