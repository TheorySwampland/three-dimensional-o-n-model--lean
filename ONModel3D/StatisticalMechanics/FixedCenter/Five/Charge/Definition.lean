module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Heat
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Average

/-! The local expenditures in the heat-flow comparison at fixed four-axis
data. The small-radius term uses only the first moment of positive visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory Set
open Split (Box law avg plus minus)
open Angular (visits tail)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- The three terms used by the real and shifted slope estimates. -/
def budget (u v : E → V) (J t : E → ℝ) (d : V → ℝ) (ℓ r k : ℝ) (K : ℕ) :=
  k ^ (1-ℓ) * (∑ i with r ≤ d i, (d i)^(-1-ℓ) * avg d (plus u v J t d) (fun w => 2*w i - d i)) +
  (∑ i with d i < r, (1 + avg d (plus u v J t d) (fun w => visits u v J t w i) / d i)) +
  r ^ (-ℓ) * ∑ i, (avg d (plus u v J t d) (fun w => tail u v J t w i K) + Real.exp (-(K:ℝ)))

/-- The sum of the two ordinary angular slope differences to power ℓ. -/
def comparison (u v : E → V) (J : E → ℝ) (d : V → ℝ) (ℓ : ℝ)
    (z : (V → ℝ) × (V → ℝ)) :=
  ∑ i, (|Angular.slope u v J 0 z.1 i - Angular.slope u v J 0 z.2 i| ^ ℓ +
    |Angular.slope u v J 0 (d-z.2) i - Angular.slope u v J 0 (d-z.1) i| ^ ℓ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
