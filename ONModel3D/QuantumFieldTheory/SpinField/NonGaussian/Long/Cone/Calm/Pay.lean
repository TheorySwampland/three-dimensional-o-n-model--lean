module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stop

/-! The price of the separated tuples split into three readings: the legs to the
ball, the two-leg responses to the rings and the two-leg responses to the pads,
each with an explicit coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Adaptive Relative
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity betaChi_pos)
open NearLeg (width)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}

/-- The common factor of the separated tuples: the weights and the cost of one tuple. -/
def tupleFactor (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C ω : ℝ) (m ℓ j : ℕ) : ℝ :=
  ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C)

/-- The number of free coordinates with one or two distinguished sites. -/
def freeCount (m n : ℕ) : ℝ := ((m:ℝ)+2) * (n:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m

/-- The coefficient of the legs to the ball. -/
def legCoef (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C C' ω R : ℝ) (m n ℓ j : ℕ) : ℝ :=
  tupleFactor ν ρ C ω m ℓ j * (((m:ℝ)+2) * (n:ℝ)^(m+1) * 4 + (padUnit ν ρ j C)⁻¹ * freeCount m n *
    (4 * C' * width ν ρ j * ((2:ℝ)^j)^3 * boxDensity ν (2^j) / R))

/-- The coefficient of the two-leg responses to the rings. -/
def ringCoef (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C ω R : ℝ) (m n ℓ j : ℕ) : ℝ :=
  tupleFactor ν ρ C ω m ℓ j * ((padUnit ν ρ j C)⁻¹ * freeCount m n * (4 * axial ν (2^j) / R))

/-- The coefficient of the two-leg responses to the pads. -/
def padCoef (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C ω : ℝ) (m n ℓ j : ℕ) : ℝ :=
  tupleFactor ν ρ C ω m ℓ j * ((padUnit ν ρ j C)⁻¹ * (((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m) * 64)

theorem owed_split (hν : IsFreeBoundaryState betaChi ν) {ρ C C' ω R : ℝ} (hC : 0 < C) (hC' : 0 ≤ C')
    (hω : 0 ≤ ω) (hR : 0 < R) {r : ↥Λ → ℝ} (hr : 0 ≤ r) (h0 : (0:Site) ∈ Λ) (Ball : Finset ↥Λ)
    (u : ↥Λ) (m n ℓ j : ℕ) :
    ENNReal.ofReal (tupleFactor ν ρ C ω m ℓ j *
        owedBall ν ρ C' r h0 Ball u j (padUnit ν ρ j C) R m n) ≤
      ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
          ∑ x ∈ Ball, ENNReal.ofReal (response (freeGraph betaChi_pos.le Λ) r u x) +
        ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) * ∑ x ∈ Ball, ∑ z ∈ ring Λ j x,
          ENNReal.ofReal (pairResponse (freeGraph betaChi_pos.le Λ) r u z x) +
        ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) * (∑ y ∈ Ball, ∑ x ∈ Ball,
          ENNReal.ofReal (pairResponse (freeGraph betaChi_pos.le Λ) r u
            (retract h0 (y.val + axisStep j)) x) +
          ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse (freeGraph betaChi_pos.le Λ) r u
            (retract h0 (y.val - axisStep j)) x)) := by
  set G := freeGraph betaChi_pos.le Λ
  set S₁ := ∑ x ∈ Ball, response G r u x
  set S₂ := ∑ x ∈ Ball, ∑ z ∈ ring Λ j x, pairResponse G r u z x
  set Sp := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (retract h0 (y.val + axisStep j)) x
  set Sm := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (retract h0 (y.val - axisStep j)) x
  have h1 : 0 ≤ S₁ := Finset.sum_nonneg fun x _ => response_nonneg ..
  have h2 : 0 ≤ S₂ := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
    pairResponse_nonneg _ hr _ _ _
  have hp : 0 ≤ Sp := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    pairResponse_nonneg _ hr _ _ _
  have hm : 0 ≤ Sm := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    pairResponse_nonneg _ hr _ _ _
  have hT : 0 ≤ tupleFactor ν ρ C ω m ℓ j :=
    mul_nonneg (pow_nonneg hω _) (mul_nonneg (div_nonneg (by positivity)
      (Threshold.axial_nonneg hν _)) (tupleCost_nonneg hν ρ _ _ _ hC))
  have hV := padUnit_pos hν ρ j hC
  have hF : 0 ≤ freeCount m n := by unfold freeCount; positivity
  have hw := (NearLeg.width_pos hν ρ j).le
  have hb := (Threshold.boxDensity_pos hν (show 0 < 2^j by positivity)).le
  have ha := Threshold.axial_nonneg hν (2^j)
  have hnear : ∑ x ∈ Ball, nearPrice ν ρ C' r u j R x =
      4 * axial ν (2^j) / R * S₂ + 4 * C' * width ν ρ j * ((2:ℝ)^j)^3 * boxDensity ν (2^j) / R * S₁ := by
    have hx (x : ↥Λ) : nearPrice ν ρ C' r u j R x =
        4 * axial ν (2^j) / R * ∑ z ∈ ring Λ j x, pairResponse G r u z x +
          4 * C' * width ν ρ j * ((2:ℝ)^j)^3 * boxDensity ν (2^j) / R * response G r u x := by
      unfold nearPrice; ring
    rw [Finset.sum_congr rfl fun x _ => hx x,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hpad : ∑ y ∈ Ball, ∑ x ∈ Ball, (pairResponse G r u (retract h0 (y.val + axisStep j)) x +
      pairResponse G r u (retract h0 (y.val - axisStep j)) x) = Sp + Sm := by
    simp only [Finset.sum_add_distrib,Sp,Sm]
  have he : tupleFactor ν ρ C ω m ℓ j * owedBall ν ρ C' r h0 Ball u j (padUnit ν ρ j C) R m n =
      legCoef ν ρ C C' ω R m n ℓ j * S₁ + ringCoef ν ρ C ω R m n ℓ j * S₂ +
        padCoef ν ρ C ω m n ℓ j * (Sp + Sm) := by
    unfold owedBall legCoef ringCoef padCoef freeCount
    rw [hnear,hpad]
    ring
  have hl : 0 ≤ legCoef ν ρ C C' ω R m n ℓ j := by unfold legCoef; positivity
  have hrg : 0 ≤ ringCoef ν ρ C ω R m n ℓ j := by unfold ringCoef; positivity
  have hpd : 0 ≤ padCoef ν ρ C ω m n ℓ j := by unfold padCoef; positivity
  rw [he]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_)
  · rw [ENNReal.ofReal_mul hl,ENNReal.ofReal_sum_of_nonneg fun x _ => response_nonneg ..]
  · rw [ENNReal.ofReal_mul hrg,ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      pairResponse_nonneg _ hr _ _ _]
    simp only [ENNReal.ofReal_sum_of_nonneg fun z _ => pairResponse_nonneg G hr u z _]
    exact le_rfl
  · rw [ENNReal.ofReal_mul hpd,ENNReal.ofReal_add hp hm,
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ => pairResponse_nonneg _ hr _ _ _,
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ => pairResponse_nonneg _ hr _ _ _]
    simp only [ENNReal.ofReal_sum_of_nonneg fun x _ => pairResponse_nonneg G hr u _ x]
    exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
