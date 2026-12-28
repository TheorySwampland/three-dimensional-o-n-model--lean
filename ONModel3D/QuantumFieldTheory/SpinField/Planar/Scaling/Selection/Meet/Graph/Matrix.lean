module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Leg
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-! The bounded template matrices used at each graph cut. The same
matrix estimate applies in the truncated polynomial seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

variable {I R : Type*} [CommRing R] {N : RingSeminorm R}
    {F G A B : Matrix I I R} {K L d : ℝ}

/-- Entry bounds for a fixed template in any coefficient seminorm. -/
def Entries (N : RingSeminorm R) (F : Matrix I I R) (K : ℝ) : Prop :=
  ∀ i j, N (F i j) ≤ K

theorem Entries.add (hf : Entries N F K) (hg : Entries N G L) :
    Entries N (F+G) (K+L) := fun i j =>
  (map_add_le_add N _ _).trans (add_le_add (hf i j) (hg i j))

variable [Fintype I]

theorem Entries.mul (hf : Entries N F K) (hg : Entries N G L) :
    Entries N (F*G) (Fintype.card I * (K*L)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (map_sum_le_sum _ _ _).trans ?_
  refine (sum_le_sum (g := fun _ => K*L) (fun k _ =>
    (map_mul_le_mul N _ _).trans (mul_le_mul (hf i k) (hg k j) (apply_nonneg _ _)
      ((apply_nonneg _ _).trans (hf i k))))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

variable [DecidableEq I]

/-- A stationary comparison of template inverses. Both endpoints use
exact inverses, with a uniform bound on their entries. -/
theorem inverse_difference (hF : F * B = 1) (hA : G * A = 1)
    (hG : Entries N G K) (hB : Entries N B K) (hd : Entries N (F - A) d) :
    Entries N (G - B) (Fintype.card I * (K * (Fintype.card I * (d*K)))) := by
  have he : G - B = G * ((F-A) * B) := by
    rw [sub_mul, hF, mul_sub, mul_one, ← mul_assoc, hA, one_mul]
  rw [he]
  exact hG.mul (hd.mul hB)

/-- Uniform bound on the formal inverse at a small finite-polynomial
radius. The template size is fixed. No analytic inverse is assumed. -/
theorem inverse_radius (hF : F * B = 1) (hA : G * A = 1)
    (hG : Entries N G K) (hd : Entries N (A - F) d)
    (hs : (Fintype.card I : ℝ)^2 * K * d ≤ 1/2) :
    Entries N B (2*K) := by
  intro i j
  have : Nonempty I := ⟨i⟩
  obtain ⟨u, _, hu⟩ := exists_max_image (univ : Finset (I × I))
    (fun a => N (B a.1 a.2)) univ_nonempty
  have hb : Entries N B (N (B u.1 u.2)) := fun i j => hu (i,j) (mem_univ _)
  have he : B = G + G * ((A-F) * B) := by
    rw [sub_mul, hF, mul_sub, mul_one, ← mul_assoc, hA, one_mul, add_sub_cancel]
  have hp := hG.add (hG.mul (hd.mul hb))
  rw [← he] at hp
  have hh := mul_le_mul_of_nonneg_right hs (apply_nonneg N (B u.1 u.2))
  exact (hb i j).trans (by linarith only [hp u.1 u.2, hh])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
