module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Recursion

/-! The estimate of the six faces with constants common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Fold
open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

open Real (exp)

private theorem round_cost {w : ℕ} {H a C : ℝ} (h : Scale n k m)
    (ha : 0 < a) (hC : 0 < C) (hH : 0 ≤ H) (hl : m ≤ w) (hw : w ≤ 16*m) :
    exp (C * ((n:ℝ)/m)^2 - a * rate 0 n m * min (n : ℝ) H) ≤
      faceCost (a/256) (1+256*C) n w H := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.wide
  have hm' : 0 < (m : ℝ) := by positivity
  have hw' : 0 < (w : ℝ) := Nat.cast_pos.mpr (hm.trans_le hl)
  have hw'' : (w : ℝ) ≤ 16*m := by exact_mod_cast hw
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.narrow; omega)
  have hstep : (n:ℝ)/m ≤ 16 * ((n:ℝ)/w) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm' hw']
    exact (mul_le_mul_of_nonneg_left hw'' hn.le).trans_eq (by ring)
  have hstep' : (w:ℝ)/n ≤ 16 * ((m:ℝ)/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hw'' hn.le
  have hb : C * ((n:ℝ)/m)^2 ≤ (1+256*C) * ((n:ℝ)/w)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep 2) hC.le).trans ?_
    nlinarith only [sq_nonneg ((n:ℝ)/w)]
  have he : (a/256) * ((w:ℝ)/n)^2 ≤ a * rate 0 n m := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hstep' 2) (by positivity : 0 ≤ a/256)).trans_eq ?_
    rw [rate]
    ring
  unfold faceCost
  exact (Real.exp_le_exp.mpr (sub_le_sub hb (mul_le_mul_of_nonneg_right he
    (le_min hn.le hH)))).trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (le_add_of_nonneg_right (by positivity)))

/-- There is no small-ratio restriction on the strip fraction in the face
estimate itself. The strip width must allow a positive interpolation grid. -/
theorem uniform (ht : Current.BoundedTwist) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (n : ℕ) (f : Observable), Test n f → ∀ H : ℝ, 0 ≤ H →
        (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
        ∀ k : ℕ, n ≤ 2*k → k ≤ n → ∀ w : ℕ, 512 ≤ w → w ≤ n →
          partialMean β ν k w f ≤ faceCost c C n w H := by
  obtain ⟨a,C,ha,_,hC,h⟩ := all ht
  refine ⟨a/256,1+256*C,by positivity,by positivity,?_⟩
  intro β ν hν n f hf H hH hread k hk hkn w hw hwn
  let m := w/8
  have hs : Scale n k m := ⟨by unfold m; omega, by unfold m; omega, hk, hkn⟩
  have hp : (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-min (n:ℝ) H) :=
    hread.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))
  refine (partialMean_le_initial hν hf k w).trans ?_
  have hu := h β ν hν n k m hs _ (initial_shape (w := w) hs (by unfold m; omega) hwn)
    f hf _ (le_min (Nat.cast_nonneg _) hH) (min_le_left _ _) hp
  exact hu.trans (round_cost hs ha hC hH (by unfold m; omega) (by unfold m; omega))

theorem faceBound (ht : Current.BoundedTwist) :
    ∃ c C : ℝ, ∃ J : ℕ, 0 < c ∧ 0 < C ∧ FaceBound c C J := by
  obtain ⟨c, C, hc, hC, h⟩ := uniform ht
  refine ⟨c, C, 512, hc, hC, Eventually.of_forall ?_⟩
  intro n β ν hν f hf H hH hread k hk hkn w hw hwn
  exact h β ν hν n f hf H hH hread k hk hkn w hw (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end
