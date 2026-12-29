module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-! A common first-order recursion controls every entry of the two-jet Gram matrix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace CostJet

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q C η : ℝ} {X Y : ℕ → ℝ → E}

/-- The same logarithmic scale law for the model and the approximating jets. -/
def Rule (q : ℝ) (X : ℕ → ℝ → E) : Prop :=
  ∀ j : ℕ, j ≤ 1 → ∀ s, HasDerivAt (X j) ((q/2) • X j s + X (j+1) s) s

noncomputable def dot (X : ℕ → ℝ → E) (i j : ℕ) (s : ℝ) := ⟪X i s, X j s⟫

private theorem entry (hX : Rule q X) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (s : ℝ) :
    HasDerivAt (dot X i j) (q*dot X i j s + dot X (i+1) j s + dot X i (j+1) s) s := by
  refine ((hX i hi s).inner ℝ (hX j hj s)).congr_deriv ?_
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  unfold dot
  ring

theorem regular (hq : 0 < q) (hX : Rule q X) (hC : 0 ≤ C)
    (hb : ∀ i : ℕ, i ≤ 1 → ∀ s, ‖X i s‖ ≤ C) :
    UniformContinuous (dot X 0 0) := by
  let K := q*C^2+C^2+C^2
  have hk : 0 ≤ K := by unfold K; positivity
  have hd (s : ℝ) := entry hX (Nat.zero_le 1) (Nat.zero_le 1) s
  have hh (s : ℝ) (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : ‖dot X i j s‖ ≤ C^2 :=
    (norm_inner_le_norm ..).trans ((mul_le_mul (hb _ hi s) (hb _ hj s)
      (norm_nonneg _) hC).trans_eq (sq _).symm)
  apply LipschitzWith.uniformContinuous (K := ⟨K,hk⟩)
  apply lipschitzWith_of_nnNorm_deriv_le (fun s => (hd s).differentiableAt)
  intro s
  change ‖deriv (dot X 0 0) s‖ ≤ K
  rw [(hd s).deriv]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (hh s _ _ (by decide) (by decide)))) (hh s _ _ (by decide) (by decide)))
  rw [norm_mul,Real.norm_of_nonneg hq.le]
  exact mul_le_mul_of_nonneg_left (hh s _ _ (by decide) (by decide)) hq.le

theorem dot_close (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hy : ∀ i : ℕ, i ≤ 2 → ∀ s, ‖Y i s‖ ≤ C)
    (he : ∀ i : ℕ, i ≤ 2 → ∀ s, ‖X i s - Y i s‖ ≤ η) :
    ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → ∀ s, |dot X i j s - dot Y i j s| ≤ (2*C+η)*η := by
  intro i j hi hj s
  have hx : ‖X i s‖ ≤ C+η :=
    (show ‖X i s‖ = ‖X i s - Y i s + Y i s‖ by rw [sub_add_cancel]).trans_le
      ((norm_add_le ..).trans ((add_le_add (he i hi s) (hy i hi s)).trans_eq (add_comm ..)))
  rw [dot,dot,← Real.norm_eq_abs]
  rw [show ⟪X i s,X j s⟫ - ⟪Y i s,Y j s⟫ =
    ⟪X i s,X j s-Y j s⟫ + ⟪X i s-Y i s,Y j s⟫ by
      rw [inner_sub_left,inner_sub_right]; ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_inner_le_norm ..).trans
    (mul_le_mul hx (he j hj s) (norm_nonneg _) (by positivity)))
      ((norm_inner_le_norm ..).trans (mul_le_mul (he i hi s) (hy j hj s) (norm_nonneg _) hη))).trans_eq ?_)
  ring

private theorem step {f g h : ℝ} (hq : 0 < q) (hf : |f| ≤ η) (hg : |g| ≤ η) (hh : |h| ≤ η) :
    |q*f+g+h| ≤ (q+2)*η := by
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (show |q*f| ≤ q*η from ?_) hg)) hh).trans_eq (by ring))
  rw [abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left hf hq.le

theorem second (hq : 0 < q) (hX : Rule q X) (hY : Rule q Y) (hη : 0 ≤ η)
    (he : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → ∀ s, |dot X i j s - dot Y i j s| ≤ η)
    (s : ℝ) :
    let D := fun t => dot X 0 0 t - dot Y 0 0 t
    |D s| ≤ (q+2)^2 * η ∧ |deriv D s| ≤ (q+2)^2 * η ∧
      |deriv (deriv D) s| ≤ (q+2)^2 * η ∧ DifferentiableAt ℝ D s ∧
      DifferentiableAt ℝ (deriv D) s := by
  let P (i j : ℕ) (r : ℝ) := dot X i j r - dot Y i j r
  let M (i j : ℕ) (r : ℝ) := q*P i j r + P (i+1) j r + P i (j+1) r
  have hd (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (r) :
      HasDerivAt (P i j) (M i j r) r := by
    refine ((entry hX hi hj r).fun_sub (entry hY hi hj r)).congr_deriv ?_
    unfold M P
    ring
  have hh (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : |M i j s| ≤ (q+2)*η :=
    step hq (he i j (by omega) (by omega) s)
      (he (i+1) j (by omega) (by omega) s) (he i (j+1) (by omega) (by omega) s)
  have h₀ := hd 0 0 (by decide) (by decide) s
  have h₁ : HasDerivAt (M 0 0) (q*M 0 0 s + M 1 0 s + M 0 1 s) s :=
    ((h₀.const_mul q).fun_add (hd 1 0 (by decide) (by decide) s)).fun_add
      (hd 0 1 (by decide) (by decide) s)
  have heq : deriv (P 0 0) = M 0 0 :=
    funext fun r => (hd 0 0 (by decide) (by decide) r).deriv
  change |P 0 0 s| ≤ _ ∧ |deriv (P 0 0) s| ≤ _ ∧ |deriv (deriv (P 0 0)) s| ≤ _ ∧
    DifferentiableAt ℝ (P 0 0) s ∧ DifferentiableAt ℝ (deriv (P 0 0)) s
  rw [heq,h₁.deriv]
  have hm : 1 ≤ q+2 := by linarith
  have hu := le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)
  refine ⟨(he 0 0 (by decide) (by decide) s).trans (le_mul_of_one_le_left hη (hm.trans hu)),
    (hh 0 0 (by decide) (by decide)).trans (mul_le_mul_of_nonneg_right hu hη),
    ?_,h₀.differentiableAt,h₁.differentiableAt⟩
  rw [pow_two,mul_assoc]
  exact step hq (hh 0 0 (by decide) (by decide)) (hh 1 0 (by decide) (by decide))
    (hh 0 1 (by decide) (by decide))

end CostJet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
