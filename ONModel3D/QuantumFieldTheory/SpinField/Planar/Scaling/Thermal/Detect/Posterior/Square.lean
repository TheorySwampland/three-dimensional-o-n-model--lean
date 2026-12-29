module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local

/-!
# The diagonal and off-diagonal terms of a weighted sum
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

variable {ι : Type} [Fintype ι] {F G : ι → Observable} {U V : ℝ} {b R : ℕ}

def pairing (β : ℝ) (r : ℕ) (X Y : Observable) :=
  ∫ ω, X ω * Y ω ∂(freeCube β r).toMeasure

theorem pairing_add {κ : Type} [Fintype κ] {F : ι → Observable} {G : κ → Observable}
    (hF : ∀ i, IsBoundedObservable (F i)) (hG : ∀ j, IsBoundedObservable (G j)) (R : ℕ) :
    pairing β R (∑ i, F i) (∑ j, G j) = ∑ i, ∑ j, pairing β R (F i) (G j) := by
  let μ := (freeCube β R).toMeasure
  have hh (i : ι) (j : κ) (_ : j ∈ Finset.univ) :
      Integrable (fun ω => F i ω * G j ω) μ := ((hF i).mul (hG j)).integrable _
  simp only [pairing, Finset.sum_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hh i))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (hh i)

theorem square_le (hF : ∀ i, IsBoundedObservable (F i))
    (hv : ∀ i, normMoment β R 2 (F i) ≤ V)
    (hU : 0 ≤ U) (hu : ∀ i j, i ≠ j → pairing β R (F i) (F j) ≤ U) :
    normMoment β R 2 (∑ i, F i) ≤ (Fintype.card ι:ℝ) * V +
      Fintype.card ι * ((Fintype.card ι:ℝ) * U) := by
  classical
  have he (X : Observable) : normMoment β R 2 X = pairing β R X X := by
    simp only [normMoment, sq_abs]
    simp only [sq, pairing]
  rw [he, pairing_add hF hF]
  have hh (i j : ι) : pairing β R (F i) (F j) ≤ (if i = j then V else 0) + U := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ← he]
      exact (hv i).trans (le_add_of_nonneg_right hU)
    · rw [ite_eq_right h, zero_add]
      exact hu i j h
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hh i j
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
     Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using ht

theorem pairing_smul (R : ℕ) (a b : ℝ) (X Y : Observable) :
    pairing β R (a • X) (b • Y) = a*b*pairing β R X Y := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm a _ b _, integral_const_mul]

theorem pairing_terms {c d : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (hF : ∀ i, IsBoundedObservable (F i)) (hG : ∀ j, IsBoundedObservable (G j))
    (hh : ∀ i j, |pairing β R (F i) (G j)| ≤ U) :
    pairing β R (∑ i, c i • F i) (∑ j, d j • G j) ≤
      Fintype.card ι * ((Fintype.card ι:ℝ) * U) := by
  rw [pairing_add (fun i => (hF i).smul (c i)) (fun j => (hG j).smul (d j))]
  have he (i j) : pairing β R (c i • F i) (d j • G j) ≤ U := by
    rw [pairing_smul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _)
        (hc i)).trans (hd j))).trans
      (hh i j)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
