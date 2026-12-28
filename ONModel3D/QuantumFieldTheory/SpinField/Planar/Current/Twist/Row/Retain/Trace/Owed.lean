module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Pad

/-! Sum the weak prices over ordered tuples. Each position needs
only its own radius and the radius of its selected pad. The graph
need not contain every lattice site outside the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (around weakPrice)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def owedBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (S : Arrival)
    (r : S.I → ℝ) (A : Finset S.I) (u : S.I) (f : Site → Site) (i : ℕ)
    (V R : ℝ) (m : ℕ) : ℝ :=
  ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * (4 * ∑ x ∈ A, response S.graph r u x) +
    V⁻¹ * ((((m:ℝ)+2) * (A.card:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m) *
        ∑ x ∈ A, nearPrice ν ρ C S r u i R x +
      ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * (64 * ∑ x ∈ A, ∑ y ∈ A,
        pairResponse S.graph r u (S.P (f (S.loc y))) x))

theorem owed (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Arrival} {v : ℕ} {r : S.I → ℝ},
      Indexed S → frame S.o v ⊆ domain S → Comparable ν S v →
      ∀ {A : Finset S.I} {u : S.I} {f : Site → Site} {i : ℕ} {V R : ℝ},
      0 ≤ r → r ≤ S.q → S.q ≤ 1 → 0 < V → 0 < R →
      GoodPads ν S v r A f i → (∀ x ∈ A, x ∈ S.panel v ∧ ring S i x ⊆ S.panel v) →
      (∀ x ∈ A, R ≤ around S.graph (ring S i) r x) →
      ∀ m : ℕ, ∑ t : Fin (m+2) → ↥A, weakPrice (state S r) f (List.ofFn fun j => S.loc (t j).val)
          (S.loc u) (Real.sqrt (r u)) V ≤ 16 * owedBound ν ρ C S r A u f i V R m := by
  obtain ⟨C,hC,hnear⟩ := near_pad hν hρ hρ'
  refine ⟨C,hC,?_⟩
  intro S v r hi hf hc A u f i V R hr0 hrq hq hV hR hA hpanel hring m
  let J := state S r
  have rad {x : S.I} (hx : x ∈ A) := hA.radius hν hi hf hc hrq hq hx (hpanel x hx).1
  have hu := Real.sqrt_nonneg (r u)
  have hdiag (x : S.I) (hx : x ∈ A) :
      Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc x)) ≤
        4 * nearPrice ν ρ C S r u i R x := by
    obtain ⟨h1,h2,_⟩ := hA x hx
    obtain ⟨h₁,h₂⟩ := hpanel x hx
    have hb := hnear hi hc (x := x) (u := u) (f := f) (i := i) hr0 hrq hq h₁ h₂ h1 h2 (rad hx).1
    have hk : 0 ≤ Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc x)) :=
      mul_nonneg hu (J.nonneg _)
    rw [nearPrice,← mul_div_assoc,le_div_iff₀ hR,mul_comm]
    refine ((mul_le_mul_of_nonneg_right (hring x hx) hk).trans hb).trans_eq ?_
    ring
  have hnp (x : S.I) (hx : x ∈ A) : 0 ≤ nearPrice ν ρ C S r u i R x := by
    have hh := (mul_nonneg hu (J.nonneg _)).trans (hdiag x hx)
    linarith only [hh]
  have hoff (x y : S.I) (hx : x ∈ A) (hy : y ∈ A) :
      Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc y)) ≤
        1024 * pairResponse S.graph r u (S.P (f (S.loc y))) x := by
    have hv := hi.right (hf (hA y hy).1)
    have hb := visit_response_le hi (u := u) (b := S.P (f (S.loc y))) (x := x)
      (rad hy).2 (rad hx).1 hr0
    rw [hv] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (pairResponse_nonneg _ hr0 _ _ _))
  have h₁ : ∑ x ∈ A, Real.sqrt (r u) * J.pair (S.loc x) (S.loc u) ≤
      64 * ∑ x ∈ A, response S.graph r u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (pair_response_le hi (u := u) (rad hx).1).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (response_nonneg ..))
  have h₂ : ∑ x ∈ A, Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc x)) ≤
      16 * ∑ x ∈ A, nearPrice ν ρ C S r u i R x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (hdiag x hx).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (hnp x hx))
  have h₃ : ∑ x ∈ A, ∑ y ∈ A, Real.sqrt (r u) * J.visit (S.loc x) (S.loc u) (f (S.loc y)) ≤
      16 * (∑ x ∈ A, nearPrice ν ρ C S r u i R x) +
        1024 * ∑ x ∈ A, ∑ y ∈ A, pairResponse S.graph r u (S.P (f (S.loc y))) x := by
    refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (Finset.sum_nonneg hnp)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => hoff x y hx hy
  rw [tuple_price_sum S J f A (S.loc u) (Real.sqrt (r u)) V m]
  have hc1 : (0:ℝ) ≤ ((m:ℝ)+2) * (A.card:ℝ)^(m+1) := by positivity
  have hc2 : (0:ℝ) ≤ ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hc1) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₂ hc1) (mul_le_mul_of_nonneg_left h₃ hc2))
    (inv_pos.mpr hV).le)).trans_eq ?_
  unfold owedBound
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
