module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Drift
import Mathlib.Algebra.Order.Star.Real

/-! The costs of all insertions of low tables into the current tables, for every order at
once: each is the cost of the product times `v ^ (-b)` and a power of the first rank, as soon as
one of the two factors is small on windows. See positive/insert.md (4), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b n : ℕ} (Λ : Scale V)
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

/-- The first rank and the number of the dyadic ranks for insertions of `b` slots. -/
structure Ranks (Λ : Scale V) (b n r₀ m : ℕ) : Prop where
  height_pos : 0 < Λ.T
  first : Λ.L + b ≤ r₀
  double : 2*b ≤ r₀
  last : b + n ≤ r₀ * 2^m

/-- The rank `r₀ * 2 ^ i` to the power `-e`. -/
def decay (r₀ i : ℕ) (e : ℝ) : ℝ := ((r₀*2^i : ℕ) : ℝ)^(-e)

theorem decay_nonneg (r₀ i : ℕ) (e : ℝ) : 0 ≤ decay r₀ i e :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem decay_sq (r₀ i : ℕ) (e : ℝ) : decay r₀ i e ^ 2 = decay r₀ i (2*e) := by
  rw [decay, decay, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

theorem sqrt_decay (r₀ i : ℕ) (e : ℝ) : √(decay r₀ i (2*e)) = decay r₀ i e := by
  rw [← decay_sq, Real.sqrt_sq (decay_nonneg _ _ _)]

/-- A low table is small on the windows of the new slots. -/
def NewGain (r₀ m : ℕ) (p : ℝ) (K : Matrix O (Fin b → V) ℝ) (α e : ℝ) : Prop :=
  norm p K ≤ α ∧ ∀ i < m, ∀ a δ t,
    norm p (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) ≤ α * decay r₀ i e

/-- A matrix of current tables is small on the windows of the old slots. -/
def OldGain (r₀ m : ℕ) (D : Matrix (Old V n) (Old V n) ℝ) (c e : ℝ) : Prop :=
  norm 4 D ≤ c ∧ ∀ i < m, ∀ s t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t
    (columnPart (oldLabel Λ (width Λ (r₀*2^i)) s) t D)) ≤ c * decay r₀ i e

/-- The rows are symmetric, as far as the neighbours are moved. -/
def Level (G : O → Old V n → C → ℝ) : Prop := ∀ o (k : Fin n) (y : Fin k.val → V) (c : Fin k.val) j,
  G o ⟨k, fun i => y (Equiv.swap (target c) c i)⟩ j = G o ⟨k,y⟩ j

variable {Λ} {r₀ m : ℕ} {K : Matrix O (Fin b → V) ℝ} {α cX cY : ℝ}

section Same

variable {F : O → Matrix (C ⊕ Old V n) (C ⊕ Old V n) ℝ} {CX : Matrix (Old V n) (Old V n) ℝ}
  {CY : Matrix C C ℝ}

/-- New slots on the side of the observation, the gain is on the low table. -/
theorem same_new {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix O (Fin b → V) ℝ}
        {F : O → Matrix (C ⊕ Old V n) (C ⊕ Old V n) ℝ} {CX : Matrix (Old V n) (Old V n) ℝ}
        {CY : Matrix C C ℝ} {α cX cY : ℝ}, Corner F CX CY → norm 4 CX ≤ cX → norm 4 CY ≤ cY →
          Level (fun o => (F o).toBlocks₂₁) → NewGain Λ r₀ m 2 K α (2*(b+3)) →
          norm 4 (observed (insertion Λ P (sameTable K fun o => (F o).toBlocks₂₁))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * √(cX*cY))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K F CX CY α cX cY} hF hX hY hs hK => ?_⟩
  have hX0 := (norm_nonneg 4 CX).trans hX
  have hY0 := (norm_nonneg 4 CY).trans hY
  have hα := (norm_nonneg 2 K).trans hK.1
  refine h Λ (schattenCosting O C (p := 4) (by norm_num)) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := sameTable K fun o => (F o).toBlocks₂₁) (fun k x y c i => ?_) (by positivity) ?_
    fun i hi a s δ => ?_
  · simp only [sameTable]
    exact congrArg (_ * ·) (hs i.1 k y c i.2)
  · refine (norm_same_free K _ (Real.sqrt_nonneg (cX*cY)) fun o => (hF.norm_le o).trans
      (Real.sqrt_le_sqrt (mul_le_mul hX hY (norm_nonneg 4 CY) hX0))).trans ?_
    exact mul_le_mul_of_nonneg_right hK.1 (Real.sqrt_nonneg _)
  · change norm 4 _ ≤ _
    rw [norm_same]
    have hd := decay_nonneg r₀ i (2*((b:ℝ)+3))
    have h1 := hF.same_mix K (newLabel Λ (width Λ (r₀*2^i)) a δ) (oldLabel Λ (width Λ (r₀*2^i)) s)
      (mul_nonneg hα hd) (hK.2 i hi a δ)
    have h2 : α^(3/2:ℝ) * (α * decay r₀ i (2*((b:ℝ)+3)))^(1/2:ℝ) = α^2 * decay r₀ i ((b:ℝ)+3) := by
      rw [Real.mul_rpow hα hd, ← Real.sqrt_eq_rpow (decay _ _ _), sqrt_decay, ← mul_assoc,
        ← Real.rpow_add' hα (by norm_num)]
      norm_num
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
    calc _ ≤ α^(3/2:ℝ) * (α * decay r₀ i (2*((b:ℝ)+3)))^(1/2:ℝ) * (cX * cY) := by
          have hK1 := hK.1
          have h3 := norm_nonneg 2 K
          have h4 := norm_nonneg 4 CX
          have h5 := norm_nonneg 4 CY
          gcongr
      _ = _ := by
          rw [h2, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hX0 hY0)]
          change _ = _ * decay r₀ i (((b:ℝ)+3)/2) ^ 2
          rw [decay_sq, mul_div_cancel₀ _ two_ne_zero]
          ring

/-- New slots on the side of the observation, the gain is on the current tables. -/
theorem same_old {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix O (Fin b → V) ℝ}
        {F : O → Matrix (C ⊕ Old V n) (C ⊕ Old V n) ℝ} {CX : Matrix (Old V n) (Old V n) ℝ}
        {CY : Matrix C C ℝ} {α cX cY : ℝ}, Corner F CX CY → norm 2 K ≤ α → norm 4 CY ≤ cY →
          Level (fun o => (F o).toBlocks₂₁) → OldGain Λ r₀ m CX cX (b+3) →
          norm 4 (observed (insertion Λ P (sameTable K fun o => (F o).toBlocks₂₁))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * √(cX*cY))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K F CX CY α cX cY} hF hK hY hs hX => ?_⟩
  have hX0 := (norm_nonneg 4 CX).trans hX.1
  have hY0 := (norm_nonneg 4 CY).trans hY
  have hα := (norm_nonneg 2 K).trans hK
  refine h Λ (schattenCosting O C (p := 4) (by norm_num)) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := sameTable K fun o => (F o).toBlocks₂₁) (fun k x y c i => ?_) (by positivity) ?_
    fun i hi a s δ => ?_
  · simp only [sameTable]
    exact congrArg (_ * ·) (hs i.1 k y c i.2)
  · refine (norm_same_free K _ (Real.sqrt_nonneg (cX*cY)) fun o => (hF.norm_le o).trans
      (Real.sqrt_le_sqrt (mul_le_mul hX.1 hY (norm_nonneg 4 CY) hX0))).trans ?_
    exact mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)
  · change norm 4 _ ≤ _
    rw [norm_same]
    have hd := decay_nonneg r₀ i ((b:ℝ)+3)
    have h1 := hF.same_max K (newLabel Λ (width Λ (r₀*2^i)) a δ) (oldLabel Λ (width Λ (r₀*2^i)) s)
      (hX.2 i hi s) (mul_nonneg hX0 hd)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
    calc _ ≤ α^2 * (cX * decay r₀ i ((b:ℝ)+3) * cY) := by
          have h3 := norm_nonneg 2 K
          have h5 := norm_nonneg 4 CY
          gcongr
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hX0 hY0)]
          change _ = _ * decay r₀ i (((b:ℝ)+3)/2) ^ 2
          rw [decay_sq, mul_div_cancel₀ _ two_ne_zero]
          ring

end Same

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
