module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Report.Prepared

/-! The numerical inequalities used to fit the low charges inside the
common thresholds, before selecting a particular protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report Filter
open Schatten (norm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
  (rate rate_le raw_eq scaled_le)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ} {τ a : ℝ}

/-- Numerical conditions at one observation scale. Here `b` pays for
the starting tables, `c` pays for the first two moving errors, `z`
pays for the exposed fourth cumulant, and `y` is the final price. -/
structure Price (p δ τ ε a b c σ z y budget : ℝ) : Prop where
  limits : ∀ B ≥ (1:ℝ), Plan.Limits p δ B a b c
  order : 128 ≤ p
  mark : 4 ≤ δ*p
  positive : 0 < σ
  nonneg : 0 ≤ ε
  fee : 6 * ε^p ≤ budget
  margin : 4*σ+b ≤ 1/4
  error : 19*σ ≤ c
  fourth : 2*z + 2*σ ≤ b
  response : √(4*τ) * (9*(a/100)) + c ≤ y
  sheet : z ≤ y
  improve : ∃ C, Plan.Uniform p C ∧ C*b ≤ ε*(a/100)

namespace Observation.Prepared

variable {P : Protocol ↥(slab s w R) K} {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {O : Observation i j ν P g m τ} {p b ε z y budget ρ A v : ℝ} {L : ℕ}

/-- One common rule for all provisional moment bounds. The deterministic
and stochastic prices use the same marks as the matrix tests. -/
theorem apply (H : O.Prepared δ a b σ) (h : Price p δ τ ε a b c σ z y budget)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v) (hρ : ρ ≤ 1) :
    let q := signal i j (slab s w R)
    let Q := scaled i j ν R (slab s w R)
    ∃ f : ℕ → Record K → Prop, (∀ k, Known k (f k)) ∧
      (∀ k < K, ∀ ξ, f k ξ → Margin P m k (center P q ν.toMeasure (g K) k ξ) Q δ) ∧
      ∀ {act}, ∀ u : Guard P q ν.toMeasure (g K) ρ act, (∀ k ξ, act k ξ → f k ξ) →
        let S := u.system O.keep O.reg
        ∃ (ι : Type) (_ : Fintype ι) (W : Threshold ι K), W.cost ε ≤ budget ∧
          (∀ ξ, ¬ f (S.time ξ) ξ → ∃ l, W.level l ≤ W.X l ξ) ∧
          ∀ B ≥ (1:ℝ), W.Bounded S.chance.tree B →
            Replies S Q P.site m (rate P (unit i j ν R)) (P.keepDrift q (g K)) p δ B z σ →
              W.Better S.chance.tree B ε ∧
              ∃ X : LowSplit S Q P.site m (Slice.slabScale s w R hA hL hv) p δ B a,
                X.l = 4*τ ∧ X.Charges y := by
  intro q Q
  have h₁ := h.limits 1 le_rfl
  have hp := zero_lt_one.trans_le h₁.order
  refine ⟨O.plan.inside δ a,O.plan.known_inside δ a,
    H.margin h₁.mark h₁.upper (h₁.small.trans (by norm_num)) h₁.bound h.margin,
    fun {act} u hu => ?_⟩
  intro S
  let W := (O.plan.scores S).tests hp δ h₁.pos
  refine ⟨_,inferInstance,W,((O.plan.scores S).cost hp δ h₁.pos h.mark h.order h.nonneg).trans h.fee,
    O.plan.reach S hp δ h₁.pos,fun B hB hW hr => ?_⟩
  have hi (ξ : Record K) (k : ℕ) (hk : k < S.time ξ) : O.plan.inside δ a k ξ :=
    hu k ξ (((u.step O.keep O.reg).mp hk) k le_rfl)
  have he := Plan.estimate (h.limits B hB) h.positive.le h.error h.fourth hi
    (H.static S) (H.phase S) (H.small u hρ) hr
  obtain ⟨C,hC,hb⟩ := h.improve
  exact Plan.improve hA hL hv he hC hb h.response h.sheet hr hW

end Observation.Prepared

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
