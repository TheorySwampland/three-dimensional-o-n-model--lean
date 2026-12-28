module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Gradient

/-!
# Single-mirror estimates of translation remainders
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Mesh.Root (shiftSum total first)

def rate : ℝ := 8 * stepCost

theorem rate_one : 1 ≤ rate := by unfold rate; linarith [stepCost_one]

theorem rate_pos : 0 < rate := zero_lt_one.trans_le rate_one

theorem gradient_with_margin (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    {h t : ℕ} (hr : r ≤ h) (ht : h < t) (hs : s ≤ 8 * (t - h))
    (hp : 0 < s) (i : Fin 3) :
    mirror ν (incr (step i) X) t ≤ rate / s * mirror ν X h := by
  refine (gradient hν hX hr ht i).trans (mul_le_mul_of_nonneg_right ?_ (mirror_nonneg ..))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp)]
  have ha : (s : ℝ) ≤ 8 * ((t-h : ℕ) : ℝ) := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_left ha stepCost_pos.le).trans_eq (by unfold rate; ring)

theorem second (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : 8 * r ≤ s) {u : Site} (hu : u ∈ box r) (i j : Fin 3) :
    mirror ν (shift u (incr (step j) (incr (step i) X))) s ≤
      (rate / s)^2 * mirror ν X (s/2) := by
  have hp : 0 < s := by omega
  let m := s/2 + s/4
  have h₁ := gradient_with_margin hν hX (by omega : r ≤ s/2)
    (by dsimp [m]; omega : s/2 < m) (by dsimp [m]; omega) hp i
  have h₂ := gradient_with_margin hν (hX.difference hν i) (by dsimp [m]; omega : r+1 ≤ m)
    (by dsimp [m]; omega : m < s-r) (by dsimp [m]; omega) hp j
  have h₃ := shift_le hν ((hX.difference hν i).difference hν j) (by omega : r+1+1 ≤ s-r)
    (by omega : s-r+r ≤ s) hu
  rw [sq, mul_assoc]
  exact h₃.trans (h₂.trans (mul_le_mul_of_nonneg_left h₁
    (div_nonneg rate_pos.le (Nat.cast_nonneg _))))

/-- The same constant controls both parts of the expansion. -/
def cost : ℝ := 9 * rate ^ 2

theorem rate_le_cost : rate ≤ cost := by
  have h := rate_one
  unfold cost
  nlinarith

theorem cost_pos : 0 < cost := rate_pos.trans_le rate_le_cost

theorem first_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : 8 * r ≤ s) (i : Fin 3) :
    mirror ν (incr (step i) X) s ≤ cost / s * mirror ν X (s/2) := by
  refine (gradient_with_margin hν hX (by omega : r ≤ s/2) (by omega : s/2 < s)
    (by omega : s ≤ 8 * (s - s/2)) (by omega) i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right rate_le_cost (Nat.cast_nonneg _)) (mirror_nonneg ..)

theorem error_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : 8 * r ≤ s) {u : Site} (hu : u ∈ box r) :
    mirror ν (remainder u X) s ≤ cost * ((r:ℝ) / s)^2 * mirror ν X (s/2) := by
  have hp : 0 ≤ (rate / s)^2 * mirror ν X (s/2) :=
    mul_nonneg (sq_nonneg _) (mirror_nonneg ..)
  refine (remainder_le hν hX hr (by omega : r+r+1 ≤ s) hp
    (fun _ hv => second hν hX hr hs hv) hu).trans_eq ?_
  unfold cost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
