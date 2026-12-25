module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The comparison of two laws which are tilted in different planes, proved in
Moderate/Coupling and used for the exchange of planes,
research/critical-state/work/moderate.md, section 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

/-- Pass from the law tilted in the plane of `a` and `b` to the law tilted in the plane of
`c` and `d`. The price `Λ` is paid at the sites where the squared radius drops by more
than the factor `K`, and their mean number is at most `δ` times the relative entropy. -/
def Transfer (N : ℕ+) (D δ : ℝ) : Prop := ∃ K : ℝ, 1 ≤ K ∧
  ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (u v : E → I) (J : E → ℝ),
    (∀ e, u e ≠ v e) → (∀ e, 0 ≤ J e) →
    (∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) →
    ∀ a b c d : Fin N, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ (t : E → ℝ) (Λ : ℝ), 0 ≤ Λ → ∀ Φ Ψ : (I → ℝ) → ℝ,
        ContinuousOn Φ (Set.Icc 0 1) → ContinuousOn Ψ (Set.Icc 0 1) →
        (∀ x y : I → ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
          Ψ y ≤ Φ x + Λ * (Finset.univ.filter fun i => K * x i < y i).card) →
        mean (exchange u v J) (fun σ : I → Spin N =>
            localRatio a b u v J 0 t σ * Ψ fun i => planar a b (σ i)) ≤
          mean (exchange u v J) (fun σ : I → Spin N =>
            localRatio c d u v J 0 t σ * Φ fun i => planar a b (σ i)) +
          Λ * δ * (mean (exchange u v J) (fun σ : I → Spin N =>
              localRatio a b u v J 0 t σ * Real.log (localRatio a b u v J 0 t σ)) -
            mean (exchange u v J) (localRatio a b u v J 0 t) *
              Real.log (mean (exchange u v J) (localRatio a b u v J 0 t)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
