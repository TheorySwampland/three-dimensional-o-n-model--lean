module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Owed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Pay

/-! Enlarge the chosen sites to a fixed ball, counting both candidate
pads. This preserves the original coefficients for the three types
of reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (axisStep padUnit)
open Long.Cone.Calm (legCoef padCoef ringCoef freeCount tupleFactor padUnit_pos tupleCost_nonneg)
open Threshold (boxDensity)
open NearLeg (width)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}

def owedBall (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) (S : Arrival) (r : S.I → ℝ)
    (Ball : Finset S.I) (u : S.I) (j : ℕ) (V R : ℝ) (m n : ℕ) : ℝ :=
  ((m:ℝ)+2) * (n:ℝ)^(m+1) * (4 * ∑ x ∈ Ball, response S.graph r u x) +
    V⁻¹ * ((((m:ℝ)+2) * (n:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m) *
        ∑ x ∈ Ball, nearPrice ν ρ C S r u j R x +
      ((m:ℝ)+2) * ((m:ℝ)+1) * (n:ℝ)^m * (64 * ∑ y ∈ Ball, ∑ x ∈ Ball,
        (pairResponse S.graph r u (S.P ((S.loc y) + axisStep j)) x +
          pairResponse S.graph r u (S.P ((S.loc y) - axisStep j)) x)))

theorem nearPrice_nonneg {C : ℝ} (hC : 0 ≤ C) {r : S.I → ℝ} (hr : 0 ≤ r) (u : S.I) (j : ℕ)
    {R : ℝ} (hR : 0 < R) (x : S.I) (hν : IsFreeBoundaryState betaChi ν) (ρ' : ℝ) :
    0 ≤ nearPrice ν ρ' C S r u j R x := by
  unfold nearPrice
  have := Threshold.axial_nonneg hν (2^j)
  have := (NearLeg.width_pos hν ρ' j).le
  have := (Threshold.boxDensity_pos hν (show 0 < 2^j by positivity)).le
  have h₁ : 0 ≤ ∑ z ∈ ring S j x, pairResponse S.graph r u z x :=
    Finset.sum_nonneg fun z _ => pairResponse_nonneg _ hr _ _ _
  have h₂ := response_nonneg S.graph r u x
  positivity

/-- The chosen set has at most n sites and lies in the ball. -/
theorem owed_le (hν : IsFreeBoundaryState betaChi ν) {ρ C : ℝ} (hC : 0 ≤ C) {r : S.I → ℝ}
    (hr : 0 ≤ r) {A Ball : Finset S.I} (hA : A ⊆ Ball) {n : ℕ}
    (hn : A.card ≤ n) (u : S.I) (j : ℕ) {V R : ℝ} (hV : 0 < V) (hR : 0 < R) (m : ℕ) :
    owedBound ν ρ C S r A u (axisPad ν S r j) j V R m ≤ owedBall ν ρ C S r Ball u j V R m n := by
  set G := S.graph
  have hc : ((A.card:ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have hp1 : (A.card:ℝ)^(m+1) ≤ (n:ℝ)^(m+1) := pow_le_pow_left₀ hc0 hc _
  have hp0 : (A.card:ℝ)^m ≤ (n:ℝ)^m := pow_le_pow_left₀ hc0 hc _
  have hVi : 0 ≤ V⁻¹ := (inv_pos.mpr hV).le
  have hresp : ∑ x ∈ A, response G r u x ≤ ∑ x ∈ Ball, response G r u x :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => response_nonneg ..
  have hnear : ∑ x ∈ A, nearPrice ν ρ C S r u j R x ≤ ∑ x ∈ Ball, nearPrice ν ρ C S r u j R x :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => nearPrice_nonneg (S := S) hC hr u j hR x hν ρ
  have hpad (y x : S.I) : pairResponse G r u (S.P (axisPad ν S r j (S.loc y))) x ≤
      pairResponse G r u (S.P ((S.loc y) + axisStep j)) x +
        pairResponse G r u (S.P ((S.loc y) - axisStep j)) x := by
    unfold axisPad
    split_ifs
    · exact le_add_of_nonneg_right (pairResponse_nonneg _ hr _ _ _)
    · exact le_add_of_nonneg_left (pairResponse_nonneg _ hr _ _ _)
  have hoff : ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (S.P (axisPad ν S r j (S.loc y))) x ≤
      ∑ y ∈ Ball, ∑ x ∈ Ball, (pairResponse G r u (S.P ((S.loc y) + axisStep j)) x +
        pairResponse G r u (S.P ((S.loc y) - axisStep j)) x) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hpad y x).trans ?_
    have hnn (y x : S.I) : 0 ≤ pairResponse G r u (S.P ((S.loc y) + axisStep j)) x +
        pairResponse G r u (S.P ((S.loc y) - axisStep j)) x :=
      add_nonneg (pairResponse_nonneg _ hr _ _ _) (pairResponse_nonneg _ hr _ _ _)
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hA
      fun x _ _ => hnn y x).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hA fun y _ _ =>
      Finset.sum_nonneg fun x _ => hnn y x
  have hS1 : 0 ≤ ∑ x ∈ A, response G r u x := Finset.sum_nonneg fun x _ => response_nonneg ..
  have hS2 : 0 ≤ ∑ x ∈ A, nearPrice ν ρ C S r u j R x :=
    Finset.sum_nonneg fun x _ => nearPrice_nonneg (S := S) hC hr u j hR x hν ρ
  have hS3 : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (S.P (axisPad ν S r j (S.loc y))) x :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pairResponse_nonneg _ hr _ _ _
  unfold owedBound owedBall
  gcongr

theorem owed_split (hν : IsFreeBoundaryState betaChi ν) {ρ C C' ω R : ℝ} (hC : 0 < C) (hC' : 0 ≤ C')
    (hω : 0 ≤ ω) (hR : 0 < R) {r : S.I → ℝ} (hr : 0 ≤ r) (Ball : Finset S.I)
    (u : S.I) (m n ℓ j : ℕ) :
    ENNReal.ofReal (tupleFactor ν ρ C ω m ℓ j *
        owedBall ν ρ C' S r Ball u j (padUnit ν ρ j C) R m n) ≤
      ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
          ∑ x ∈ Ball, ENNReal.ofReal (response S.graph r u x) +
        ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) * ∑ x ∈ Ball, ∑ z ∈ ring S j x,
          ENNReal.ofReal (pairResponse S.graph r u z x) +
        ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) * (∑ y ∈ Ball, ∑ x ∈ Ball,
          ENNReal.ofReal (pairResponse S.graph r u
            (S.P ((S.loc y) + axisStep j)) x) +
          ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse S.graph r u
            (S.P ((S.loc y) - axisStep j)) x)) := by
  set G := S.graph
  set S₁ := ∑ x ∈ Ball, response G r u x
  set S₂ := ∑ x ∈ Ball, ∑ z ∈ ring S j x, pairResponse G r u z x
  set Sp := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (S.P ((S.loc y) + axisStep j)) x
  set Sm := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (S.P ((S.loc y) - axisStep j)) x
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
  have hnear : ∑ x ∈ Ball, nearPrice ν ρ C' S r u j R x =
      4 * axial ν (2^j) / R * S₂ + 4 * C' * width ν ρ j * ((2:ℝ)^j)^3 * boxDensity ν (2^j) / R * S₁ := by
    have hx (x : S.I) : nearPrice ν ρ C' S r u j R x =
        4 * axial ν (2^j) / R * ∑ z ∈ ring S j x, pairResponse G r u z x +
          4 * C' * width ν ρ j * ((2:ℝ)^j)^3 * boxDensity ν (2^j) / R * response G r u x := by
      unfold nearPrice; ring
    rw [Finset.sum_congr rfl fun x _ => hx x,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hpad : ∑ y ∈ Ball, ∑ x ∈ Ball, (pairResponse G r u (S.P ((S.loc y) + axisStep j)) x +
      pairResponse G r u (S.P ((S.loc y) - axisStep j)) x) = Sp + Sm := by
    simp only [Finset.sum_add_distrib,Sp,Sm]
  have he : tupleFactor ν ρ C ω m ℓ j * owedBall ν ρ C' S r Ball u j (padUnit ν ρ j C) R m n =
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
