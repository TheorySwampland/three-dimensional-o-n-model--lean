module

import Mathlib.Tactic.FinCases

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Leg

/-! Every channel of the ordinary calibrated table is graded.
Its coefficient at a weighted radius is controlled by the same
unweighted linear probes in the scaled input direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

open Arm (Ordinary Graded)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k j : ℕ} (U : Ordinary X)

theorem direction_le {p : X → Direction} (h : Graded p) (hj : j ≤ k)
    (r : ℝ) (x : X) :
    |coeff j (p x)| * |r|^j ≤ testNorm k 1 (p (r • x)) := by
  obtain ⟨u,hu⟩ := h j
  have he : coeff j (p (r • x)) = r^j * coeff j (p x) := by
    rw [← hu,← hu,u.map_smul_univ (fun _ => r) (fun _ => x)]
    simp
  have hh := coeff_le_radius realNorm k 1 hj (p (r • x))
  rwa [he,realNorm_eq,abs_mul,abs_pow,abs_one,one_pow,mul_one,mul_comm] at hh

theorem channel_graded {o : U.Ω} (ho : o ∈ U.atoms) {i : Option U.I} (hi : i ∈ U.legs.insertNone)
    (j : Fin 3) : Graded (fun x => (U.table x).channel o i j) := by
  cases i with
  | none =>
    fin_cases j
    · exact Graded.one
    · exact U.law o ho
    · exact Graded.zero
  | some i =>
    have hv := some_mem_insertNone.mp hi
    fin_cases j
    · exact U.marginal o ho i hv
    · exact (U.pair o ho i hv).root (fun x => (U.input o i x).pair_zero)
    exact Graded.forecast (U.input o i) (U.marginal o ho i hv)
      (U.pair o ho i hv) (U.marked o ho i hv)

def gauge (k : ℕ) (x : X) (o : U.Ω) : Option U.I → ℝ
  | none => 1 + testNorm k 1 (U.density o x)
  | some i => 1 + testNorm k 1 (U.input o i x).density +
      testNorm k 1 (U.input o i x).pair + testNorm k 1 (U.input o i x).marked

theorem channel_bound (x : X) (o : U.Ω) (i : Option U.I) (t : Fin 3) :
    testNorm k 1 ((U.table x).channel o i t) ≤ (rootCost k * gauge U k x o i)^degree k := by
  cases i with
  | none =>
    have hc : 1 ≤ rootCost k := (by norm_num : (1:ℝ) ≤ 4).trans (four_le k)
    have hh : 1 ≤ gauge U k x o none := le_add_of_nonneg_right (apply_nonneg ..)
    have he := (le_mul_of_one_le_left (zero_le_one.trans hh) hc).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hc hh) (by unfold degree; omega : degree k ≠ 0))
    refine le_trans ?_ he
    fin_cases t
    · exact (test_one k 1).le.trans hh
    · exact le_add_of_nonneg_left zero_le_one
    · exact (map_zero (testNorm k 1)).le.trans (zero_le_one.trans hh)
  | some i =>
    let a := U.input o i x
    have hd := apply_nonneg (testNorm k 1) a.density
    have hp := apply_nonneg (testNorm k 1) a.pair
    have hm := apply_nonneg (testNorm k 1) a.marked
    have hb := leg_bound k a (B := gauge U k x o (some i))
      (by rw [gauge]; dsimp only [a] at *; linarith)
      (by rw [gauge]; dsimp only [a] at *; linarith)
      (by rw [gauge]; dsimp only [a] at *; linarith)
      (by rw [gauge]; dsimp only [a] at *; linarith)
    fin_cases t
    · exact hb.1
    · exact hb.2.1
    exact hb.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
