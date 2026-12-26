module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Lift

/-! Unnormalized profile integrands for the inserted word and its anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

def changePrice (G : Graph N V E) (L : ℝ) (Y : Finset E) (k m : ℕ) : ℝ :=
  Real.exp (Elevate.cost G.β * Y.card) * (2 * (m + 1 : ℝ) * L ^ 7) ^ m * L ^ (8 * k)

def volumePrice (N : ℕ+) (X : Finset V) (Y : Finset E) : ℝ :=
  Raise.constant N ^ X.card * 2 ^ (4 * Y.card)

def expense (G : Graph N V E) (L : ℝ) (X : Finset V) (Y : Finset E) (k m : ℕ) : ℝ :=
  volumePrice N X Y * changePrice G L Y k m

theorem volumePrice_pos (N : ℕ+) (X : Finset V) (Y : Finset E) :
    0 < volumePrice N X Y := by
  have h := Raise.constant_pos N
  unfold volumePrice
  positivity

theorem changePrice_pos (G : Graph N V E) (hL : 4 ≤ L) (Y : Finset E) (k m : ℕ) :
    0 < changePrice G L Y k m := by
  have hl := Elevate.cutoff_pos hL
  unfold changePrice
  positivity

theorem expense_pos (G : Graph N V E) (hL : 4 ≤ L) (X : Finset V) (Y : Finset E) (k m : ℕ) :
    0 < expense G L X Y k m :=
  mul_pos (volumePrice_pos N X Y) (changePrice_pos G hL Y k m)

variable [Fintype V] [Fintype E] [Fintype J]

def weight (G : Graph N V E) (s : ℝ) (ξ : J → XY.Charge (Table V E)) (b : J → ℝ)
    (q : XY.Charge (Table V E)) (p : Profile N V E) : ℝ :=
  G.rho s p * XY.coefficient (Sum.elim (graph G) ξ) (Sum.elim (rates G s p) b) q

theorem weight_nonneg (G : Graph N V E) (hs : 0 < s) (ξ : J → XY.Charge (Table V E))
    (hb : ∀ j, 0 ≤ b j) (q : XY.Charge (Table V E)) (hp : Positive p) :
    0 ≤ weight G s ξ b q p :=
  mul_nonneg (Elevate.rho_pos G hs p).le
    (XY.coefficient_nonneg _ (sum_nonneg (rates_nonneg G hs hp) hb) _)

theorem weight_le (G : Graph N V E) (hs : 0 < s) (ξ : J → XY.Charge (Table V E))
    (b : J → ℝ) (q : XY.Charge (Table V E)) (p : Profile N V E) :
    weight G s ξ b q p ≤ weight G s ξ b 1 p := by
  unfold weight
  rw [XY.coefficient_one]
  apply mul_le_mul_of_nonneg_left _ (Elevate.rho_pos G hs p).le
  exact (div_le_one (XY.partition_pos _ _ _)).mp (XY.Current.fourier_le_one _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
