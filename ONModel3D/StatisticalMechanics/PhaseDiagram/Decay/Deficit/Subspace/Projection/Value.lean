module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Grid

/-! Point evaluation on a parity cell via three copies of the quadratic-node
extrapolation. The same coefficients apply at every spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset Polynomial
open Table.Smooth (coefficient)

variable {o x : Site} {d k : ℕ} {f g : Site → ℝ}

/-- The affine change of variable absorbs the spacing, including zero. -/
theorem line_pow (x a : ℤ) (q : ℕ) {e : ℕ} (he : e < k) :
    ∑ i ∈ range k, coefficient 1 k i * ((x + a * Mirror.step q i : ℤ):ℝ)^e = (x:ℝ)^e := by
  let P : ℝ[X] := C (x:ℝ) + C ((a:ℝ) * q) * X
  have hP : P.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])))
  have hd : (P^e).degree < k := by
    refine degree_le_natDegree.trans_lt ?_
    have h : (P^e).natDegree < k :=
      natDegree_pow_le.trans_lt ((Nat.mul_le_mul_left e hP).trans_lt (by simpa using he))
    exact_mod_cast h
  have h := Table.Smooth.extrapolate (by decide : 0 < 1) k (P^e) hd
  simp only [eval_pow, P, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_add, Int.cast_mul, Mirror.step_cast, Table.Smooth.node, Table.Smooth.node]
  push_cast
  ring

def coeff (k : ℕ) (i : Triple) : ℝ := ∏ c, coefficient 1 k (i c)

/-- Each admissible grid reconstructs the value at the base point. -/
def Fits (o : Site) (d k : ℕ) (x : Site) (f : Site → ℝ) : Prop :=
  ∀ q ∈ cube (width d k), ∑ i ∈ cube k, coeff k i * f (sample o d x q i) = f x

theorem Fits.monomial (o : Site) (d : ℕ) (x : Site) {e : Triple} (he : ∀ c, e c < k) :
    Fits o d k x fun y => ∏ c, (y c:ℝ)^e c := by
  intro q _
  let p (c : Fin 3) (i : ℕ) := coefficient 1 k i *
    ((x c + stride o d x c * Mirror.step (q c) i : ℤ):ℝ)^e c
  refine Eq.trans ?_ (prod_congr rfl fun c _ => line_pow (x c) (stride o d x c) (q c) (he c))
  rw [prod_univ_sum (fun _ : Fin 3 => range k) p]
  refine sum_congr rfl fun i _ => ?_
  simp only [p, sample, coeff, prod_mul_distrib]

theorem Fits.zero (o : Site) (d k : ℕ) (x : Site) : Fits o d k x (fun _ => 0) :=
  fun _ _ => by simp

theorem Fits.add (hf : Fits o d k x f) (hg : Fits o d k x g) :
    Fits o d k x (fun y => f y + g y) := by
  intro q hq
  simp only [mul_add, sum_add_distrib, hf q hq, hg q hq]

theorem Fits.mul (hf : Fits o d k x f) (a : ℝ) : Fits o d k x (fun y => a * f y) := by
  intro q hq
  simp only [mul_left_comm (coeff k _) a, ← mul_sum, hf q hq]

theorem Fits.sum {ι : Type} [Fintype ι] {v : ι → Site → ℝ} (hv : ∀ i, Fits o d k x (v i)) :
    Fits o d k x (fun y => ∑ i, v i y) := by
  intro q hq
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hv i q hq

theorem coeff_sq_le {i : Triple} (hi : i ∈ cube k) : coeff k i ^ 2 ≤ 64 := by
  have h : |coeff k i| ≤ ∏ _ : Fin 3, (2:ℝ) := by
    rw [coeff, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ =>
      Table.Smooth.coefficient_le (by decide) (mem_range.mp (Fintype.mem_piFinset.mp hi c))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
