module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence.Stable

/-! A reflected reading gives a bound on the square of a
filtered difference. Only one endpoint must have rapid decay after
filtering. The reflected endpoint can use a rough geometric bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence

open Filter
open scoped Topology InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a q B D : ℝ} {x y : ℕ → E} {w : ℕ → F} {r : List ℝ}

def Gram (x y : ℕ → E) (w : ℕ → F) :=
  ∀ n m, ⟪w n,w m⟫_ℝ = ⟪x n,y m⟫_ℝ

theorem Gram.step (h : Gram x y w) (a : ℝ) :
    Gram (step a x) (step a y) (step a w) := by
  intro n m
  unfold Gram at h
  simp only [Recurrence.step,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,h]

theorem Gram.apply (h : Gram x y w) (r : List ℝ) :
    Gram (apply r x) (apply r y) (apply r w) := by
  induction r generalizing x y w with
  | nil => exact h
  | cons a r ih => exact ih (h.step a)

def Growth (x : ℕ → E) (q : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C * q ^ n

theorem Growth.step (h : Growth x q) (hq : 0 ≤ q) (a : ℝ) : Growth (step a x) q := by
  obtain ⟨C,hC,hx⟩ := h
  refine ⟨C*(q+|a|),by positivity,fun n => ?_⟩
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (hx (n+1)) (mul_le_mul_of_nonneg_left (hx n) (abs_nonneg _))).trans_eq ?_
  rw [pow_succ]
  ring

theorem Growth.apply (h : Growth x q) (hq : 0 ≤ q) (r : List ℝ) :
    Growth (apply r x) q := by
  induction r generalizing x with
  | nil => exact h
  | cons a r ih => exact ih (h.step hq a)

theorem Gram.summable (h : Gram x y w) (hx : Growth x B) (hy : Growth y D)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : B * D < 1) :
    Summable (fun n => ‖w n‖) := by
  obtain ⟨C,hC,hc⟩ := hx
  obtain ⟨M,hM,hm⟩ := hy
  have hh := summable_geometric_of_lt_one (Real.sqrt_nonneg (B*D))
    (by nlinarith [Real.sq_sqrt (show 0 ≤ B*D by positivity)])
  refine (hh.mul_left (Real.sqrt (C*M))).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm n, pow_mul,Real.sq_sqrt (by positivity)]
  rw [← real_inner_self_eq_norm_sq,h n n]
  refine (real_inner_le_norm ..).trans ?_
  refine (mul_le_mul (hc n) (hm n) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem Gram.limit [CompleteSpace F] (h : Gram x y w) (hr : Stable r)
    (hx : Growth (Recurrence.apply (1 :: r) x) B) (hy : Growth y D)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : B * D < 1) :
    ∃ z, Tendsto w atTop (𝓝 z) :=
  Recurrence.limit hr ((h.apply _).summable hx (hy.apply hD _) hB hD hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence
end
