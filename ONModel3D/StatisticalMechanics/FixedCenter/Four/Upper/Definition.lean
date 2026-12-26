module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Parameter

/-! Data at one observation outcome in the large magnetization estimate.
The matrices and the two error terms are non-normalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper

variable {I : Type}

def probability (u α : ℝ) := u ^ (12.88 - 2 * α)
def cutoff (u α : ℝ) := u ^ (2.70 + 0.28 * α)
def slack (u : ℝ) := u ^ (-0.0001 : ℝ)

/-- The conditional magnetic, harmonic and transverse moments, together
with the actual diagonal and two-site costs after sampling. -/
structure Data (I : Type) where
  x : I → ℝ
  A : I → ℝ
  K : Matrix I I ℝ
  B : I → I → ℝ
  H : I → I → ℝ
  D : I → ℝ
  R : I → I → ℝ
  ε : I → ℝ
  δ : I → I → ℝ

/-- The last alternative covers direct use of the unmodified field. -/
structure Sample (d : Data I) (t L : ℝ) : Prop where
  diag_nonneg : ∀ i, 0 ≤ d.D i
  pair_nonneg : ∀ i j, 0 ≤ d.R i j
  eps_nonneg : ∀ i, 0 ≤ d.ε i
  delta_nonneg : ∀ i j, 0 ≤ d.δ i j
  diag : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ b ≤ L * (d.x i + t * L) + d.ε i ∧
    t * d.D i ≤ L * b ∧ d.D i * d.A i ≤ L * b ^ 2
  pair : ∀ i j, ∃ z : ℝ, 0 ≤ z ∧
    z ≤ L * (d.H i j + t * d.K i j * (L + d.δ i j)) ∧
    d.R i j * d.B i j ≤ z ^ 2 ∧
    (t * d.R i j ≤ z ∨ d.R i j ≤ L * (d.H i j ^ 2 / d.B i j))

variable [Fintype I]

def expense (h t M : ℝ) (d : Data I) : ℝ :=
  M * (t * (∑ i, d.D i) + h * ∑ i, ∑ j, d.R i j)

def samplingError (h : ℝ) (d : Data I) : ℝ :=
  (∑ i, d.ε i) + h * ∑ i, ∑ j, d.K i j * d.δ i j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
