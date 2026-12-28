module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Far

/-! The same schedule applies to both surveys of an insertion. The
zeroth channel uses the original signal control. The differentiated
channels use a common bound in the marked point's length units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I : Type} [Fintype I] {L C : ℝ}

theorem rowCost_le (hL : 64 ≤ L) (hC : 0 ≤ C) (hc : C ≤ 500 * Real.exp L)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    rowCost I C L ≤ Real.exp (-L) := by
  let A := Real.exp L
  let t := Real.exp (-(L ^ 2))
  have ha : 65 ≤ A := by unfold A; linarith [Real.add_one_le_exp L]
  have h₁ : 1 ≤ A := by linarith
  have h₀ : 0 < A := by linarith
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hn : (Fintype.card I : ℝ) ≤ A := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hm
    unfold A
    linarith [Real.add_one_le_exp L, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have h₂ := pow_le_pow_left₀ (show (0 : ℝ) ≤ 65 by norm_num) ha 2
  have h₃ := pow_le_pow_left₀ (show (0 : ℝ) ≤ 65 by norm_num) ha 3
  have hb : C ≤ A ^ 3 := by
    refine hc.trans ?_
    change 500 * A ≤ _
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) h₀.le
  have hu : 36 * Fintype.card I * (504 * C ^ 2 * t) ≤ A ^ 16 * t := by
    calc
      _ ≤ A * A * (A ^ 2 * (A ^ 3) ^ 2 * t) := by
        gcongr <;> linarith
      _ = A ^ 10 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide)) ht
  have hv : 108 * (Fintype.card I : ℝ) ^ 2 * (8192 * C ^ 3 * t) ≤ A ^ 16 * t := by
    calc
      _ ≤ A ^ 2 * A ^ 2 * (A ^ 3 * (A ^ 3) ^ 3 * t) := by
        gcongr <;> linarith
      _ = _ := by ring
  refine (add_le_add hu hv).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ A) (by positivity :
    0 ≤ A ^ 16 * t)).trans ?_
  rw [← mul_assoc, ← pow_succ']
  unfold A t
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  nlinarith [sq_nonneg (L - 64)]

theorem MotionBound.mono {T : Grid.Table I} {ν : Grid.Law} {p : Part} {A B : ℝ}
    (h : MotionBound T ν p A) (hle : A ≤ B) : MotionBound T ν p B := by
  obtain ⟨g, hi, hb, he⟩ := h
  exact ⟨g, hi, hb, he.trans hle⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Chain.Report Chain.Variation

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {R D : ℝ}
    {ω : Sample} {k : Label} {S : Finset Label}

def PriceAt (k : ℕ) (W : Grid.Window) (L : ℕ) : Prop :=
  ∀ d ∈ Set.Icc 1 (Real.exp (L : ℝ)),
    Acceleration.orderedPrice (motionRate k W / d ^ 4) (motionBudget k W * d ^ 4) *
      (1 + (L : ℝ)) ^ 10 ≤ Real.exp ((L : ℝ) ^ 2)

theorem eventually_price (k : ℕ) : ∀ᶠ L : ℕ in atTop, PriceAt k W L :=
  tendsto_natCast_atTop_atTop.eventually
    (Acceleration.eventually_orderedPrice (motionRate k W) (motionBudget k W))

theorem survey_motion (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hs : S ⊆ N.enlarged ω k) (j : ↥S) (p : Part)
    (h : Schedule ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ))
    (h₀ : Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L) :
    Chain.MotionBound (N.survey W ν r ω k S j) ν p (Real.exp (-(L : ℝ))) := by
  obtain ⟨hS, hv, hu⟩ := N.controlled_survey W hν hc hs r j
  have hsign (i : ↥S × Fin 2) :
      Posterior.Controlled ν (Signal.rate (27 * W.price N.k ^ 2)) (max 2 (27 * W.price N.k ^ 2))
        ((N.survey W ν r ω k S j).signal i) :=
    W.controlled_channel hν N.hk (N.length_four _) (N.height_le _ _) (Or.inl rfl) _ _ _ _
  have h₁ := N.depth_one k.1
  have h₂ := motionRate_pos W N.k
  have h₃ := motionBudget_one W N.k
  have hR : 0 < motionRate N.k W / N.depth k.1 ^ 4 := by positivity
  have hB : 1 ≤ motionBudget N.k W * N.depth k.1 ^ 4 :=
    one_le_mul_of_one_le_of_one_le h₃ (one_le_pow₀ h₁)
  have hz : 1 ≤ 500 * N.depth k.1 := by linarith
  have ht := Chain.Central.motion (T := N.survey W ν r ω k S j) h₀ p hz h hm
    (N.survey_pos W ν r hs j) hsign hR hB hS hv hu (hp _ ⟨h₁, hd⟩)
  exact ht.mono (Chain.rowCost_le h.size (zero_le_one.trans hz)
    (mul_le_mul_of_nonneg_left hd (by norm_num)) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
