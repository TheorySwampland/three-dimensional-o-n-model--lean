module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Constant

/-! Radius costs for the averaged slope estimates of `centerstep/rate.md`.
No restriction on the angular shift is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both)

variable {N : ℕ+} {l r : ℝ}

section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {a b c d : Fin N} {u v : E → V} {J : E → ℝ} {D : ℝ}
  (ha : Distinct a b c d) (h : Network u v J D) (s : E → ℝ)
include ha h

theorem integrable_sum_shift : Integrable (fun η => weight a b c d u v J s η *
    ∑ i, shift u v J s (total a b c d η) i) (prior V N) :=
  integrable_sum (integrable_shift ha h s)

theorem integrable_sum_tail (K : ℝ) : Integrable (fun η => weight a b c d u v J s η *
    ∑ i, tailAvg u v J s (total a b c d η) i K) (prior V N) :=
  integrable_sum (fun i => integrable_tail ha h s i K)

theorem integrable_sum_above (hN : 6 ≤ N.val) (hl : 1 ≤ l) (hl' : l < 2) (r : ℝ) :
    Integrable (fun η => weight a b c d u v J s η *
      ∑ i, above u v J s (total a b c d η) i l r) (prior V N) := by
  obtain ⟨_, _, hY⟩ := radius_bound hN
  exact integrable_sum (fun i => integrable_above ha h s (hY ha) i hl hl' r)

theorem integrable_sum_below (hN : 6 ≤ N.val) (hr : 0 < r) :
    Integrable (fun η => weight a b c d u v J s η *
      ∑ i, below u v J s (total a b c d η) i r) (prior V N) := by
  obtain ⟨_, _, hY⟩ := radius_bound hN
  exact integrable_sum (fun i => integrable_below ha h s (hY ha) i hr)

end

/-- The inverse moment above the threshold and the discarded cost below it.
The common normalization is left on both sides of the inequalities. -/
theorem bound (hN : 6 ≤ N.val) (D : ℝ) (hl : 1 ≤ l) (hl' : l < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {a b c d : Fin N}, Distinct a b c d → ∀ {u v : E → V} {J : E → ℝ}, Network u v J D →
      ∀ (s : E → ℝ) (K : ℕ) {r : ℝ}, 0 < r → r ≤ 1 →
      let R := total (V := V) a b c d
      let W := weight a b c d u v J s
      let A := ∫ η, W η * ∑ i, shift u v J s (R η) i ∂prior V N
      let T := ∫ η, W η * ∑ i, tailAvg u v J s (R η) i K ∂prior V N
      let M := (Fintype.card V : ℝ) * ∫ η, W η ∂prior V N
      (∫ η, W η * ∑ i, (if r ≤ R η i then R η i ^ (-l-1) * shift u v J s (R η) i else 0)
        ∂prior V N) ≤ C*(1+(K:ℝ))^(4*(N.val+1))*A + C*r^(-l)*(T + Real.exp (-(K:ℝ))*M) ∧
      (∫ η, W η * ∑ i, (if R η i < r then 1 + visitAvg u v J s (R η) i / R η i else 0)
        ∂prior V N) ≤ C*(1+(K:ℝ))*r*M + C*T := by
  obtain ⟨C, hC, hY⟩ := radius_bound hN
  obtain ⟨B, hB, hb⟩ := coefficients hC D l N.val
  refine ⟨B, hB, ?_⟩
  intro V E _ _ _ a b c d ha u v J h s K r hr hr' R W A T M
  have hw (η) : 0 < W η := weight_pos _ _ _ _ _ _ h.strength s _
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun η => (hw η).le)
  have hA : 0 ≤ A := integral_nonneg_of_ae ((ae_box ha).mono fun η hη =>
    mul_nonneg (hw η).le (Finset.sum_nonneg fun i _ => shift_nonneg u v h.strength s hη i))
  have hT : 0 ≤ T := integral_nonneg_of_ae ((ae_box ha).mono fun η hη =>
    mul_nonneg (hw η).le (Finset.sum_nonneg fun i _ => tailAvg_nonneg h s hη i K))
  obtain ⟨h₁,h₂⟩ := hb K hr hr' hA hT hM
  have hR := hY ha
  constructor
  · refine le_trans ?_ h₁
    exact sum_budget ha h s K (A := fun y i => above u v J s y i l r)
      (F := fun y i => high l r (y i) * imbalance u v J s y i)
      (sq_nonneg _) (by positivity) (by unfold decay; positivity)
      (fun _ hy i => mass_above h s hy i l r)
      (fun i => integrable_radius i (continuous_imbalance u v J s i) (integrable_high hR hl hl' r))
      (fun _ hy i => mul_nonneg (high_nonneg l r (hy.pos i).le)
        (imbalance_nonneg u v h.strength s hy i))
      (fun _ hy i => by simpa only [Function.update_self] using hR.above_budget hC h s hy i K hl hl' hr hr')
  · refine le_trans ?_ h₂
    exact sum_budget ha h s K (A := fun y i => below u v J s y i r)
      (F := fun y i => belowMass u v J s y i r) le_rfl (by positivity) (by positivity)
      (fun _ hy i => mass_below h s hy i r)
      (fun i => integrable_belowMass h s hR i hr)
      (fun _ hy i => belowMass_nonneg h s hy i r)
      (fun _ hy i => hR.below_budget hC h s hy i K hr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
