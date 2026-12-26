module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Family

/-! The degree hypothesis shared by the angular and radial estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five

open Finset MeasureTheory
open Moderate.Exchange

structure Network {V E : Type} [Fintype E] [DecidableEq V] (u v : E → V) (J : E → ℝ) (D : ℝ) : Prop where
  off : ∀ e, u e ≠ v e
  strength : ∀ e, 0 ≤ J e
  degree : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D
  nonneg : 0 ≤ D

/-- A comparison for two tables with a pointwise bound on the ratio of their radii. -/
def Stable {V E : Type} [Fintype V] [Fintype E] (u v : E → V) (J : E → ℝ) (p c C : ℝ) : Prop :=
  ∀ y w : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ,
      p * tableGain u v J t y ≤
        tableGain u v J (fun e => p * t e) w + C * ∑ i, |w i - y i|

theorem stable (D : ℝ) {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C ≥ (0:ℝ), ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → Stable u v J p c C := by
  obtain ⟨C,hC,hh⟩ := gain_stable D hp hc hc1
  exact ⟨C,hC,fun {V E _ _ _ u v J} h => hh V E u v J h.off h.strength h.degree⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five
end
