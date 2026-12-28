module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Scale

/-! # Control of dyadic averages by unsmoothed square sums -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

def mass (f : Field) (z : Node) (l : ℕ) := ∑ w ∈ square z l, f w

theorem mass_double (f : Field) (z : Node) (n : ℕ) :
    mass f z (2^(n+1)) =
      mass f z (2^n) + mass f (z+dy n) (2^n) +
      (mass f (z+dx n) (2^n) + mass f (z+dx n+dy n) (2^n)) := by
  simp only [mass, sum_square, pow_succ, mul_two, sum_range_add, sum_add_distrib]
  simp only [dx, dy, add_assoc, Prod.mk_add_mk, zero_add, add_zero]
  exact congrArg (_ + ·) (add_left_comm _ _ _)

theorem smear_sum (n : ℕ) (f : Field) (z : Node) :
    ((2:ℝ)^n)^2 * smear dx dy n f z = mass f z (2^n) := by
  induction n generalizing z with
  | zero => simp [smear, mass, sum_square, Prod.mk_zero_zero]
  | succ n ih =>
    rw [smear, mass_double, ← ih, ← ih, ← ih, ← ih]
    unfold mix
    rw [pow_succ]
    ring

theorem smooth_mass {a b : Axis} (ha : Small a) (hb : Small b)
    (n : ℕ) (f : Field) (z : Node) :
    ((2:ℝ)^n)^2 * |smooth a b n f z| ≤ mass (fun v => |f v|) z (3 * 2^n) := by
  have hn : 0 < (2:ℕ)^n := by positivity
  let L := mass (fun v => |f v|) z (3 * 2^n)
  let P (x : ℝ) := ((2:ℝ)^n)^2 * |x| ≤ L
  have hp (x y : ℝ) (hx : P x) (hy : P y) : P ((x+y)/2) := by
    unfold P at *
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hx, hy, mul_le_mul_of_nonneg_left (abs_add_le x y)
      (sq_nonneg ((2:ℝ)^n))]
  refine smear_local ha hb n (smear dx dy n f) P hp z 1 ?_ z (mem_square.mpr (by omega))
  intro w hw
  unfold P
  rw [← abs_of_nonneg (sq_nonneg ((2:ℝ)^n)), ← abs_mul, smear_sum]
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  rw [mem_square] at hw
  exact square_le (by omega) (by omega) (by omega) (by omega)

theorem sum_diff (f : ℕ → ℝ) (l : ℕ) :
    (∑ i ∈ range l, (f (i+1) - f i)) = f l - f 0 := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih]; ring

theorem mass_mixed (f : Field) (z : Node) (n : ℕ) :
    mass (diff (dx 0) (diff (dy 0) f)) z (2^n) = diff (dx n) (diff (dy n) f) z := by
  let g (i j : ℕ) := f (z+(i,j))
  have hx (i : ℕ) :
      (∑ j ∈ range (2^n), diff (dx 0) (diff (dy 0) f) (z+(i,j))) =
        (g (i+1) (2^n) - g (i+1) 0) - (g i (2^n) - g i 0) := by
    rw [← sum_diff (g (i+1)), ← sum_diff (g i), ← sum_sub_distrib]
    simp only [diff, g, dx, dy, pow_zero, add_assoc, Prod.mk_add_mk, add_zero]
  rw [mass, sum_square]
  simp_rw [hx]
  rw [sum_diff (fun i => g i (2^n) - g i 0)]
  simp only [g, diff, dx, dy, add_assoc, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_zero_zero]

theorem smooth_mixed (f : Field) (z : Node) (n : ℕ) (L : ℝ)
    (h : ∀ w ∈ square z (4*2^n), |f w| ≤ L) :
    ((2:ℝ)^n)^2 * |smooth dx dy n (diff (dx 0) (diff (dy 0) f)) z| ≤ 4*L := by
  have hn : 0 < (2:ℕ)^n := by positivity
  let P (x : ℝ) := ((2:ℝ)^n)^2 * |x| ≤ 4*L
  have hp (x y : ℝ) (hx : P x) (hy : P y) : P ((x+y)/2) := by
    unfold P at *
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hx, hy, mul_le_mul_of_nonneg_left (abs_add_le x y)
      (sq_nonneg ((2:ℝ)^n))]
  refine smear_local small_dx small_dy n _ P hp z 1 ?_ z (mem_square.mpr (by omega))
  intro w hw
  unfold P
  rw [← abs_of_nonneg (sq_nonneg ((2:ℝ)^n)), ← abs_mul, smear_sum, mass_mixed]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_
  have hh (v : Node) (hv : v ∈ square z (4*2^n)) : |f v| ≤ L := h v hv
  have hs : ∀ x y u v : ℝ, x ≤ L → y ≤ L → u ≤ L → v ≤ L → x + y + (u + v) ≤ 4*L :=
    by intros; linarith
  apply hs
  all_goals
    apply hh
    rw [mem_square] at hw ⊢
    first | omega | (simp only [Prod.fst_add, Prod.snd_add, dx, dy]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
