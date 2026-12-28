module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Slot

/-! Local preparation of mutually separated heat slots gives preparation
of a complete Taylor coefficient. No approximation is required on the
partial diagonals or at bonds outside the weakened ring. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Forest (Dominated exponent mass positions volumeFactor volumeFactor_pos)
open scoped Classical

variable {B K n M J k : ℕ} {T : ℕ → ℝ} {p : Pair} {a C ε δ D η : ℝ}

theorem averaged {U : (Fin k → LatticeBond) → ℝ}
    (hn : 0 < n) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hd : mass M n (fun x => if near δ n x then |U x| else 0) ≤ ε)
    (ho : ∀ x ∈ positions (Fin k) M n, ¬near δ n x → p.Prepared (U x) D η) :
    p.Prepared (mass M n U / k.factorial) ((volumeFactor M ^ k) ^ 2 * D)
      (volumeFactor M ^ k * η + ε) := by
  let S := positions (Fin k) M n
  let W := ((n : ℝ)^3)^k * k.factorial
  let V := volumeFactor M ^ k
  let f (x : Fin k → LatticeBond) := if near δ n x then |U x| else 0
  have hp (x) : 0 ≤ f x := ite_nonneg (abs_nonneg _) le_rfl
  have hW : 0 < W := by unfold W; positivity
  have hc : (S.card : ℝ) ≤ V * W := by
    have hv := volume_bound (Fin k) M hn
    rw [Fintype.card_fin] at hv
    have hV : 0 < V := pow_pos (volumeFactor_pos M) _
    exact hv.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (by positivity) (by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k))) hV.le)
  have hh (x) (hx : x ∈ S) : p.Prepared (U x) D (η + f x) := by
    by_cases h : near δ n x
    · exact p.prepared_zero hD (by simpa [f,h] using hη)
    · exact (ho x hx h).mono (le_add_of_nonneg_right (hp x))
  have he := Pair.prepared_average hW hc hD hh
  rw [mass, Fintype.card_fin, div_div]
  refine he.mono ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div, mul_div_right_comm]
  refine add_le_add (mul_le_mul_of_nonneg_right ((div_le_iff₀ hW).mpr hc) hη) ?_
  have hW' : ((n : ℝ)^3)^k ≤ W :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k))
  rw [mass, Fintype.card_fin] at hd
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun x _ => hp x)
    (by positivity) hW').trans hd

/-- A preparation estimate is needed only for separated lists of bonds
that really occur in the annular tilt. -/
def Separated (p : Pair) (B K : ℕ) (T : ℕ → ℝ) (n J k : ℕ) (δ D η : ℝ) : Prop :=
  ∀ x : Fin k → LatticeBond, (∀ j, x j ∈ bonds B K n) → ¬ near δ n x →
    p.Prepared (∫ σ, Thermal.Dose.Cumulant.corrected (XY.freeState betaChi) T 1 n J x
      Finset.univ σ * p.X σ ∂vacuum) D η

theorem Separated.averaged (h : Separated p B K T n J k δ D η)
    (hn : Ring.Fits B K n) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hd : mass 1 n (fun x => if near δ n x then |Slot.kernel B K T n J p.X k x| else 0) ≤ ε) :
    p.Prepared (PowerSeries.coeff k (series B K T n (Slot.multiplier B K T n J) p.X))
      ((volumeFactor 1 ^ k) ^ 2 * D) (volumeFactor 1 ^ k * η + ε) := by
  rw [Slot.coefficient hn]
  refine Wall.averaged (lt_of_lt_of_le (by decide) hn.outer_steps) hD hη hd ?_
  intro x _ hx
  by_cases hi : ∀ j, x j ∈ bonds B K n
  · rw [Slot.kernel_eq _ _ _ _ _ _ _ hi]
    exact h x hi hx
  · rw [Slot.kernel_zero _ _ _ _ _ _ _ hi]
    exact p.prepared_zero hD (by simpa using hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
