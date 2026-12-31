module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Average

/-! Local seminorm estimates for lattice averages. All translations used
in the estimates stay in the specified enlarged cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth

open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (step step_mem add_mem origin_mem)
open QuantumFieldTheory.SpinField.Critical (Cut.box_subset)
open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def Bound (q : Seminorm ℝ E) (r : ℕ) (F : Table E) (A : ℝ) : Prop :=
  ∀ x ∈ box r, q (F x) ≤ A

variable {q : Seminorm ℝ E} {r t h : ℕ} {i : Fin 3} {I : List (Fin 3)}
  {F G : Table E} {A B : ℝ}

theorem Bound.center (hf : Bound q r F A) : q (F 0) ≤ A :=
  hf 0 (origin_mem _)

theorem Bound.mono (hf : Bound q r F A) (ht : t ≤ r) (hB : A ≤ B) : Bound q t F B :=
  fun x hx => (hf x (Cut.box_subset ht hx)).trans hB

theorem Bound.add (hf : Bound q r F A) (hg : Bound q r G B) : Bound q r (F + G) (A + B) :=
  fun x hx => (map_add_le_add q _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem Bound.sub (hf : Bound q r F A) (hg : Bound q r G B) : Bound q r (F - G) (A + B) :=
  fun x hx => (map_sub_le_add q _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem axis_mem (i : Fin 3) (h : ℕ) : h • step i ∈ box h := by
  induction h with
  | zero => simpa only [zero_smul] using origin_mem 0
  | succ h ih =>
    rw [succ_nsmul]
    exact add_mem ih (step_mem i)

theorem seminorm_mean_le {f : ℕ → E} (hh : 0 < h) (H : ∀ j < h, q (f j) ≤ A) :
    q ((h : ℝ)⁻¹ • ∑ j ∈ range h, f j) ≤ A := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (h:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((map_sum_le_sum q _ _).trans
    (sum_le_sum fun j hj => H _ (mem_range.mp hj))) (by positivity)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem Bound.axis (hh : 0 < h) (i : Fin 3) (hf : Bound q (r+h) F A) :
    Bound q r (mean h i F) A := by
  intro x hx
  exact seminorm_mean_le hh fun j hj => hf _ (add_mem hx
    (Cut.box_subset hj.le (axis_mem i j)))

theorem Bound.average (hh : 0 < h) (hf : Bound q (r+h*I.length) F A) :
    Bound q r (average h I F) A := by
  induction I generalizing r with
  | nil => simpa only [Smooth.average, List.length_nil, mul_zero, add_zero] using hf
  | cons i I ih =>
    rw [List.length_cons, Nat.mul_succ, add_comm (h*I.length), ← add_assoc] at hf
    rw [Smooth.average]
    exact Bound.axis hh i (ih hf)

theorem Bound.step_le (hh : 0 < h) (hf : Bound q (r+h) (delta i F) A) :
    Bound q r (F - mean h i F) (h*A) := by
  have hA := (apply_nonneg q _).trans hf.center
  intro x hx
  have he : F x - mean h i F x = (h:ℝ)⁻¹ •
      ∑ j ∈ range h, (F x - F (x + j • step i)) := by
    rw [mean, sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, inv_smul_smul₀ (by positivity)]
  rw [Pi.sub_apply, he]
  refine seminorm_mean_le hh fun j hj => ?_
  rw [← neg_sub, map_neg_eq_map, ← sum_delta j i F x]
  refine (map_sum_le_sum q _ _).trans ((sum_le_sum fun k hk =>
    hf _ (add_mem hx (Cut.box_subset ((mem_range.mp hk).trans hj).le (axis_mem i k)))).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hA

theorem average_error (hh : 0 < h)
    (hf : ∀ i : Fin 3, Bound q (r+h*I.length) (delta i F) A) :
    Bound q r (F - average h I F) ((I.length : ℝ) * h * A) := by
  induction I generalizing r with
  | nil =>
    intro x _
    simp [average]
  | cons i I ih =>
    have hs : r + h * (i::I).length = r + h + h * I.length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    simp only [hs] at hf
    have hm := Bound.step_le (F := F) (i := i) hh
      ((hf i).mono (Nat.le_add_right ..) le_rfl)
    have hd := Bound.axis hh i (ih (r := r+h) hf)
    rw [average, show F - mean h i (average h I F) =
      F - mean h i F + mean h i (F - average h I F) by rw [mean_sub]; abel]
    refine (hm.add hd).mono le_rfl (le_of_eq ?_)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth
end
