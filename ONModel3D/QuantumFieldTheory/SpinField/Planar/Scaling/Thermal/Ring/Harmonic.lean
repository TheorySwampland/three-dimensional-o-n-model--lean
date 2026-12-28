module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wire

/-! The harmonic power bound in `temperature/wire.md` (1) by the finite
XY switching expansion. All negative labels are at the same vertex.
A single reversal at that vertex suffices, with no multiplicity factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open NonGaussian.Bridge.Orientation NonGaussian.Bridge.Arm

variable {I E : Type} [Fintype I]

/-- Move one positive label until it reaches the unique sink. Away from
the sink the background charge is nonnegative, so the reversed departure
count is dominated by the original degree factor. -/
private theorem reverse_sink (l : List (I × I)) (a b : I) (n : ℕ) (x : I) :
    let p := (evaluation a / evaluation b) ^ n / evaluation b
    orient l (evaluation x * p) ≤ orient l (reversePair (evaluation x * p) x b) := by
  classical
  intro p
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing x with
  | h l ih =>
    by_cases hx : b = x
    · rw [hx, reverse_contact]
    have hp : AtSite x p (leg x a * n) := by
      intro z
      change ((evaluation a / evaluation b) ^ n) (Pi.mulSingle x z) /
        evaluation b (Pi.mulSingle x z) = _
      rw [ContinuousMonoidHom.pow_apply]
      change (evaluation a (Pi.mulSingle x z) / evaluation b (Pi.mulSingle x z)) ^ n /
        evaluation b (Pi.mulSingle x z) = _
      rw [evaluation_single, evaluation_single, show leg x b = 0 from ite_eq_right hx,
        zpow_zero, div_one, div_one, zpow_mul, zpow_natCast]
    have hn : 0 ≤ leg x a * (n : ℤ) :=
      mul_nonneg (by exact_mod_cast leg_nonneg x a) (Int.natCast_nonneg n)
    have hd : 0 < degree x l + (1 + ((leg x a * (n : ℤ) : ℤ) : ℝ)) :=
      add_pos_of_nonneg_of_pos (degree_nonneg x l)
        (add_pos_of_pos_of_nonneg zero_lt_one (by exact_mod_cast hn))
    apply le_of_mul_le_mul_left _ hd
    rw [← active_departure l hp]
    refine le_trans (depart_mono x l ?_) (depart_reverse_active_le l hp hn hx)
    exact fun y w hw => ih w hw y

private theorem reverse_dipole (l : List (I × I)) (a b : I) (n : ℕ) :
    let p := evaluation a / evaluation b
    orient l (p ^ (n + 1)) ≤ orient l (p ^ n / p) := by
  intro p
  have he : evaluation a * (p ^ n / evaluation b) = p ^ (n + 1) := by
    rw [pow_succ', ← mul_div_assoc, mul_comm (evaluation a), mul_div_assoc, mul_comm (p ^ n)]
  have hr : reversePair (p ^ (n + 1)) a b = p ^ n / p := by
    rw [reversePair, ← inv_div, show evaluation a / evaluation b = p from rfl, pow_succ,
      sq, ← mul_assoc, mul_inv_cancel_right, div_eq_mul_inv]
  have h := reverse_sink l a b n a
  dsimp only at h
  rw [he, hr] at h
  exact h

variable [Fintype E] (g : Graph I E)

/-- Peel a single unit from a repeated dipole. This includes vanishing
couplings and coincident vertices and requires no division by a moment. -/
theorem harmonic_step (a b : I) (n : ℕ) :
    let p := evaluation a / evaluation b
    fourier g.charge g.coupling (p ^ (n + 1)) ≤
      fourier g.charge g.coupling (p ^ n) * fourier g.charge g.coupling p := by
  intro p
  have h := Switch.Mass.fourier_product g g.nonneg (p ^ (n + 1)) 1
  rw [fourier_one, mul_one (fourier _ _ _)] at h
  refine h.mono (Switch.Mass.fourier_product g g.nonneg (p ^ n) p) g.nonneg fun l => ?_
  rw [mul_one, div_one, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (reverse_dipole l a b n) (orient_nonneg _ _)

/-- Every harmonic of a pair of roots on a finite zero-field ferromagnetic
XY graph is bounded above by the corresponding power of the first. -/
theorem harmonic_le_pow (a b : I) (n : ℕ) :
    fourier g.charge g.coupling ((evaluation a / evaluation b) ^ n) ≤
      fourier g.charge g.coupling (evaluation a / evaluation b) ^ n := by
  induction n with
  | zero => simp [fourier_one]
  | succ n ih =>
    rw [pow_succ (fourier _ _ _)]
    exact (harmonic_step g a b n).trans
      (mul_le_mul_of_nonneg_right ih (fourier_nonneg _ g.nonneg _))

/-- For the wired graph the remaining comparison is with the original
window moments. The signs and the harmonic power bound follow here. -/
theorem Wire.of_graph (a b : I) {M P : ℝ}
    (h : ∃ r s : ℝ, r ≤ M ∧ s ≤ M ∧
      |P| ≤ fourier g.charge g.coupling ((evaluation a / evaluation b) ^ 4) *
        Real.sqrt r * Real.sqrt s) :
    Wire M P (fourier g.charge g.coupling (evaluation a / evaluation b))
      (fourier g.charge g.coupling ((evaluation a / evaluation b) ^ 4)) :=
  ⟨⟨fourier_nonneg _ g.nonneg _, Current.fourier_le_one _ _ _⟩,
    ⟨fourier_nonneg _ g.nonneg _, harmonic_le_pow g a b 4⟩, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
