module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Jump
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rectangle

/-! Arithmetic for the tested single-step square bound and a positive kernel with
one bound on each diagonal block. See onset/jump.md (1), (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset Schatten

variable {n c X : Type} [Fintype n] [Fintype c] {M N : Matrix n c ℝ} {s s' : ℝ}

theorem Jump.scale (h : Jump M s) (t : ℝ) : Jump (t • M) (t^2 * s) := by
  intro J _ Y r b hr hb ht ho
  rw [Matrix.smul_mul,show total (t • (M * Y)) = t^2 * total (M * Y) from by
    simp only [total,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_sum]]
  exact (mul_le_mul_of_nonneg_left (h Y r b hr hb ht ho) (sq_nonneg t)).trans_eq (by ring)

theorem Jump.sub (h : Jump M s) (h' : Jump N s') : Jump (M-N) (2*s+2*s') := by
  have hs : Jump ((-1:ℝ) • N) (((-1:ℝ)^2)*s') := h'.scale (-1)
  rw [neg_one_smul,show (-1:ℝ)^2 = 1 by norm_num,one_mul] at hs
  rw [sub_eq_add_neg]
  intro J _ X
  exact h.add hs X

theorem Jump.scale_sq (h : Jump M (s^2)) {t : ℝ} (ht : |t| ≤ 2) :
    Jump (t • M) ((2*s)^2) := by
  refine Jump.mono (h.scale t) ?_
  rw [mul_pow,← sq_abs t]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (sq_nonneg _)

theorem Jump.grow (h : Jump M (s^2)) (hs : 0 ≤ s) (hs' : s ≤ s') : Jump M (s'^2) :=
  h.mono (pow_le_pow_left₀ hs hs' _)

theorem Jump.three {P : Matrix n c ℝ} (h : Jump M (s^2)) (h' : Jump N (s^2))
    (h'' : Jump P (s^2)) : Jump (M+N+P) ((4*s)^2) :=
  Jump.mono (Jump.add (h.add h') h'') (by nlinarith [sq_nonneg s])

variable [DecidableEq n] [DecidableEq c] {a b : ℝ}

theorem jump_product {Y : Type} [Fintype Y] [DecidableEq Y] (U : Matrix n Y ℝ) (V : Matrix c Y ℝ)
    (hU : norm 7 U ≤ a) (hV : norm 8 V ≤ b) :
    Jump (U * Vᵀ) ((4 * (a * b))^2) := by
  have h : Jump (Uᵀᵀ * Vᵀ) (16 * (norm 7 Uᵀ * norm 8 Vᵀ)^2) := jump_pair Uᵀ Vᵀ
  rw [transpose_transpose,Schatten.norm_transpose (by norm_num),
    Schatten.norm_transpose (by norm_num)] at h
  intro J _ X
  refine Jump.mono h ?_ X
  rw [mul_pow 4,show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _))
    (mul_le_mul hU hV (norm_nonneg _ _) ((norm_nonneg _ _).trans hU)) _) (by norm_num)

variable {e : n → ℕ} {p : n → X} {k : ℕ} {w w' : n → ℝ} {D G : X → X → ℝ}

theorem jump_positive (hD : Kernel D)
    (hr : √(norm (7/2) (Schatten.lift e w p k D)) ≤ a)
    (hc : √(norm 4 (Schatten.lift e w' p k D)) ≤ b) :
    Jump (raise e w w' p k D) ((4*(a*b))^2) := by
  let A := Schatten.lift (Sum.elim e e) (Sum.elim w' w) (Sum.elim p p) k D
  obtain ⟨U,V,hU,hV,h⟩ := exists_corner (show A.PosSemidef from lift_pos hD _)
  change √(norm (7/2) A.toBlocks₂₂) ≤ a at hr
  change √(norm 4 A.toBlocks₁₁) ≤ b at hc
  rw [hU,norm_transpose_mul_self (by norm_num),show (2:ℝ)*(7/2)=7 by norm_num,
    Real.sqrt_sq (norm_nonneg _ _)] at hr
  rw [hV,norm_transpose_mul_self (by norm_num),show (2:ℝ)*4=8 by norm_num,
    Real.sqrt_sq (norm_nonneg _ _)] at hc
  change Jump A.toBlocks₂₁ _
  rw [h,← transpose_transpose V]
  apply jump_product
  · rwa [Schatten.norm_transpose (by norm_num)]
  · rwa [Schatten.norm_transpose (by norm_num)]

theorem sqrt_double_le {q : ℝ} (hq : 1 < q) (hD : Kernel D)
    (h : Kernel fun a b => 2 * G a b - D a b)
    (ha : √(norm q (Schatten.lift e w p k G)) ≤ a) :
    √(norm q (Schatten.lift e w p k D)) ≤ 2 * a := by
  have h₁ : Below (Schatten.lift e w p k D) ((2:ℝ) • Schatten.lift e w p k G) := by
    have h₂ := lift_pos (e := e) (c := w) (p := p) h k
    rw [lift_sub] at h₂
    have h₃ : Schatten.lift e w p k (fun a b => 2 * G a b) = (2:ℝ) • Schatten.lift e w p k G :=
      raise_smul _ _ _
    rwa [h₃] at h₂
  have hn := norm_mono hq.le (lift_pos hD _) h₁
  rw [Schatten.norm_smul hq,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hn
  exact Real.sqrt_le_iff.mpr ⟨by linarith [(Real.sqrt_le_iff.mp ha).1],
    by nlinarith [(Real.sqrt_le_iff.mp ha).2,sq_nonneg a]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
