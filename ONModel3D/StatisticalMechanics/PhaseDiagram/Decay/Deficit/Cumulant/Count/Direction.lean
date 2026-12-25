module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Direction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Three independent bounds on the nine directions bound a vector, the constant three in
lemma 10 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Module
open Table.Rank

/-- The value of a direction at a vector. -/
def pair (a : Fin 9) (y : Fin 3 → ℝ) : ℝ := ∑ c, direction a c * y c

theorem pair_sub (a : Fin 9) (y z : Fin 3 → ℝ) : pair a (y - z) = pair a y - pair a z := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_le (a : Fin 9) {y : Fin 3 → ℝ} {B : ℝ} (h : ∀ c, |y c| ≤ B) : |pair a y| ≤ 2 * B := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  rw [pair, Fin.sum_univ_three, abs_le]
  fin_cases a <;> simp [direction, integer] <;> constructor <;> linarith

/-- The cofactors are at most three times the determinant. -/
theorem cofactor_le : ∀ a b c : Fin 9, (minor a b c).det ≠ 0 →
    (let p := integer a; let q := integer b; let r := integer c; let d := (minor a b c).det
    |q 1 * r 2 - q 2 * r 1| + |p 1 * r 2 - p 2 * r 1| + |p 1 * q 2 - p 2 * q 1| ≤ 3 * |d| ∧
    |q 0 * r 2 - q 2 * r 0| + |p 0 * r 2 - p 2 * r 0| + |p 0 * q 2 - p 2 * q 0| ≤ 3 * |d| ∧
    |q 0 * r 1 - q 1 * r 0| + |p 0 * r 1 - p 1 * r 0| + |p 0 * q 1 - p 1 * q 0| ≤ 3 * |d|) := by
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem combine_le {u v w X Y Z d y B : ℝ} (hd : d ≠ 0) (hB : 0 ≤ B)
    (h : |u| + |v| + |w| ≤ 3 * |d|) (e : d * y = u * X - v * Y + w * Z) (hX : |X| ≤ B)
    (hY : |Y| ≤ B) (hZ : |Z| ≤ B) : |y| ≤ 3 * B := by
  have h1 : |d| * |y| ≤ |d| * (3 * B) := by
    rw [← abs_mul, e]
    calc |u * X - v * Y + w * Z| ≤ |u * X| + |v * Y| + |w * Z| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ |u| * B + |v| * B + |w| * B := by
          simp only [abs_mul]; gcongr
      _ = (|u| + |v| + |w|) * B := by ring
      _ ≤ 3 * |d| * B := mul_le_mul_of_nonneg_right h hB
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 (abs_pos.2 hd)

/-- Three independent bounds. -/
theorem triple_le {a b c : Fin 9} (h : (minor a b c).det ≠ 0) {y : Fin 3 → ℝ} {B : ℝ}
    (ha : |pair a y| ≤ B) (hb : |pair b y| ≤ B) (hc : |pair c y| ≤ B) (k : Fin 3) :
    |y k| ≤ 3 * B := by
  have hB := (abs_nonneg _).trans ha
  obtain ⟨h0, h1, h2⟩ := cofactor_le a b c h
  have hd : (((minor a b c).det : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
  have ed : (((minor a b c).det : ℤ) : ℝ) =
      direction a 0 * direction b 1 * direction c 2 - direction a 0 * direction b 2 * direction c 1 -
        direction a 1 * direction b 0 * direction c 2 + direction a 1 * direction b 2 * direction c 0 +
          direction a 2 * direction b 0 * direction c 1 - direction a 2 * direction b 1 * direction c 0 := by
    rw [Matrix.det_fin_three]; push_cast; rfl
  generalize (minor a b c).det = d at h0 h1 h2 hd ed
  have c0 := (Int.cast_le (R := ℝ)).2 h0
  have c1 := (Int.cast_le (R := ℝ)).2 h1
  have c2 := (Int.cast_le (R := ℝ)).2 h2
  push_cast at c0 c1 c2
  have e (a : Fin 9) : pair a y = direction a 0 * y 0 + direction a 1 * y 1 + direction a 2 * y 2 := by
    rw [pair, Fin.sum_univ_three]
  have k0 : |y 0| ≤ 3 * B := by
    refine combine_le hd hB c0 ?_ ha hb hc
    rw [ed, e, e, e]; simp only [direction]; ring
  have k1 : |y 1| ≤ 3 * B := by
    refine combine_le (X := -pair a y) (Y := -pair b y) (Z := -pair c y) hd hB c1 ?_
      (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [ed, e, e, e]; simp only [direction]; ring
  have k2 : |y 2| ≤ 3 * B := by
    refine combine_le hd hB c2 ?_ ha hb hc
    rw [ed, e, e, e]; simp only [direction]; ring
  fin_cases k
  exacts [k0, k1, k2]

/-- Directions without an independent triple span at most a plane. -/
theorem rank_le_two {S : Set (Fin 9)}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (minor a b c).det = 0) :
    finrank ℝ (Submodule.span ℝ (direction '' S)) ≤ 2 := by
  by_contra hn
  obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (direction '' S)
  let g (k : Fin 3) : Fin 3 → ℝ := f (Fin.castLE (by omega) k)
  have hg : LinearIndependent ℝ g := hi.comp _ (Fin.castLE_injective _)
  choose s hs he using hf
  let a (k : Fin 3) := s (Fin.castLE (by omega) k)
  have e : g = Matrix.of ![direction (a 0), direction (a 1), direction (a 2)] := by
    funext k
    fin_cases k <;> exact (he _).symm
  have h1 : (Matrix.of ![direction (a 0), direction (a 1), direction (a 2)]) =
      (minor (a 0) (a 1) (a 2)).map (Int.castRingHom ℝ) := by
    ext i j
    fin_cases i <;> rfl
  rw [e] at hg
  have h2 := ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of
    ![direction (a 0), direction (a 1), direction (a 2)])).1 hg).map Matrix.detMonoidHom
  rw [Matrix.coe_detMonoidHom, h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    h _ (hs _) _ (hs _) _ (hs _), map_zero] at h2
  exact not_isUnit_zero h2

/-- The directions along the layer. -/
def along : Fin 3 → Fin 9 := ![1, 2, 7]

/-- Two bounds along the layer bound both coordinates along it. -/
theorem along_le {m n : Fin 3} (h : m ≠ n) {y : Fin 3 → ℝ} {B : ℝ} (hm : |pair (along m) y| ≤ B)
    (hn : |pair (along n) y| ≤ B) : |y 1| ≤ 2 * B ∧ |y 2| ≤ 2 * B := by
  have h1 := abs_le.1 hm
  have h2 := abs_le.1 hn
  rw [pair, Fin.sum_univ_three] at h1 h2
  rw [abs_le, abs_le]
  fin_cases m <;> fin_cases n <;> simp [direction, integer, along] at h h1 h2 ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
