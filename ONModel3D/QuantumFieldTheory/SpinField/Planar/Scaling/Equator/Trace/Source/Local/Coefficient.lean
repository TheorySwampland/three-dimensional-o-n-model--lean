module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Control

/-! Apply the transferred derivative estimate to a bounded potential.
Only tuples with nonzero weight need a support and an amplitude
bound. The weight can include a joint cutoff of several slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Difference (delta step)
open Selection.Observation.Estimate renaming weight → testWeight
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n M r : ℕ}
    {a : Spacing} {f : Fin n → RealTest} {u : Site} {C B : ℝ}
    {w : (Fin n → Site) → ℝ} {A : (Fin n → Site) → Site → ℝ}

def coefficient (r : ℕ) (w : (Fin n → Site) → ℝ)
    (A : (Fin n → Site) → Site → ℝ) (x : Fin n → Site) (y : Site) :=
  w x * blur r (blur r (blur r (A x))) y

def columnCost (M r : ℕ) (C B : ℝ) : ℝ :=
  (box (M + 3)).card * (C * ((12 / (2 * (r : ℝ) + 1)) ^ 3 * B))

theorem columnCost_nonneg (M r : ℕ) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ columnCost M r C B := by
  unfold columnCost
  positivity

theorem coefficient_bound (D : Finset Site) (l : Fin n → Fin 2)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Capacity ν f C)
    (hw : ∀ x, |w x| ≤ |testWeight ν a f x|) (hB : 0 ≤ B)
    (hA : ∀ x, w x ≠ 0 → (∀ y, |A x y| ≤ B) ∧
      ∀ y ∉ box M, blur r (blur r (blur r (A x))) y = 0)
    (i k : Fin 3) (hu : u ∈ box 1) :
    size ν (move u (strainTable D l (coefficient r w A) M i k) -
        strainTable D l (coefficient r w A) M i k) ≤ columnCost M r C B := by
  refine strainTable_bound D l _ (a := a) hν hc ?_ i k hu (by positivity) ?_
  · intro x y hy
    by_cases hx : w x = 0
    · simp [coefficient, hx]
    rw [coefficient, (hA x hx).2 y hy, mul_zero]
  intro x y
  by_cases hx : w x = 0
  · simp only [coefficient, delta, hx, zero_mul, sub_zero, abs_zero]
    positivity
  let d := delta k (delta i (blur r (blur r (blur r (A x)))))
  have he (z : Site) : delta k (delta i (coefficient r w A x)) z = w x * d z := by
    simp only [delta, coefficient, d, mul_sub]
  rw [he, he, ← mul_sub, abs_mul, mul_comm |w x|]
  exact mul_le_mul (blur_third r (hA x hx).1 i k hu y) (hw x) (abs_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
