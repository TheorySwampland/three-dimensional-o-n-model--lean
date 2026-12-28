module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Cancel

/-! # Integral identity for the angular sum in recentered coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

variable {U : ℝ} {t : Spacing} {m : ℕ}

private theorem integral_total (m : ℕ) (k : Fin n) (L : Set (Space n))
    (hi : ∀ l b j s i, IntegrableOn (fun q => cutoff m t q *
      word K Δ t f A k l b j s i (chart k t j s q)) L) :
    (∫ q in L, cutoff m t q * total K Δ f A k t q) =
      ∑ l, ∑ b, ∑ j, ∑ s, weight (Insertion.pair b) j s *
        ∑ i, ∫ q in L, cutoff m t q * word K Δ t f A k l b j s i (chart k t j s q) := by
  let F := fun l b j s i q => cutoff m t q * word K Δ t f A k l b j s i (chart k t j s q)
  let B := fun l b j s q => weight (Insertion.pair b) j s * ∑ i, F l b j s i q
  let μ := (volume : Measure (Space n)).restrict L
  have hb (l b j s) : Integrable (B l b j s) μ :=
    (integrable_finsetSum _ fun i _ => hi l b j s i).const_mul _
  have hj (l b j) : Integrable (fun q => ∑ s, B l b j s q) μ :=
    integrable_finsetSum _ fun s _ => hb l b j s
  have ha (l b) : Integrable (fun q => ∑ j, ∑ s, B l b j s q) μ :=
    integrable_finsetSum _ fun j _ => hj l b j
  have hl (l) : Integrable (fun q => ∑ b, ∑ j, ∑ s, B l b j s q) μ :=
    integrable_finsetSum _ fun b _ => ha l b
  have he (q : Space n) : cutoff m t q * total K Δ f A k t q =
      ∑ l, ∑ b, ∑ j, ∑ s, B l b j s q := by
    simp only [total, angular, B, F, Finset.mul_sum, mul_left_comm (cutoff m t q)]
  simp only [he]
  rw [integral_finsetSum _ fun l _ => hl l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun b _ => ha l b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun j _ => hj l b j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun s _ => hb l b j s]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold B F
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi l b j s i]

theorem radial_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hA : IsWindow A) (hb : Support f A R U) (hd : 0 ≤ d)
    (ht : t.val ≤ 1) (hm : 2 * shellSize m ≤ d*t.val) (k : Fin n) :
    radialIntegral K Δ B t f A m k =
      price Δ B * ∫ q in window n (R+d) d, cutoff m t q * total K Δ f A k t q := by
  obtain ⟨_,_,hh⟩ := moving_mass hν hS h hA hb hd k
  have he (l b j s i) := transfer_term hb hd ht hm k l b j s i (hh t ht l b j s i).1
  have hu := integral_reading (K := K) Δ B t (gated m k f A)
    (fun l b j s i => (he l b j s i).1)
  have hv : radialIntegral K Δ B t f A m k =
      ∫ Y, reading K Δ B t (gated m k f A) Y := by
    unfold radialIntegral frozen gated tests
    simp only [reading_mul]
  rw [hv, hu.2, integral_total m k _ (fun l b j s i => (he l b j s i).2.1), price_scale]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun i _ => ?_
  rw [(he l b j s i).2.2]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
