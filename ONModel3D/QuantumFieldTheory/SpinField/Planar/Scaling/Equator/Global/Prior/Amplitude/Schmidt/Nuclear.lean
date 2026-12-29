module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The nuclear bound of a real matrix by duality

A matrix has nuclear size at most `c` if every contraction pairs with it
to at most `c`. This controls the small Schmidt weights of any matrix
that is close in mean square, without a decomposition of the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open Matrix

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

def Contraction (W : Matrix ι κ ℝ) : Prop :=
  ∀ a b, (a ⬝ᵥ W *ᵥ b)^2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b)

def pair (W F : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, W i j * F i j

def Nuclear (F : Matrix ι κ ℝ) (c : ℝ) : Prop := ∀ W, Contraction W → pair W F ≤ c

theorem dot_self_nonneg (a : ι → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_self_nonneg (F : Matrix ι κ ℝ) : 0 ≤ pair F F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_sub_right (W F G : Matrix ι κ ℝ) : pair W (F - G) = pair W F - pair W G := by
  simp only [pair,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem pair_smul_left (s : ℝ) (W F : Matrix ι κ ℝ) : pair (s • W) F = s * pair W F := by
  simp only [pair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem pair_young (W F : Matrix ι κ ℝ) : 2 * pair W F ≤ pair W W + pair F F := by
  simp only [pair,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg (W i j - F i j)]

theorem pair_close (G K F : Matrix ι κ ℝ) :
    pair (G - F) (G - F) ≤ 2 * pair (G - K) (G - K) + 2 * pair (K - F) (K - F) := by
  simp only [pair,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg ((G i j - K i j) - (K i j - F i j))]

section Bessel

variable [DecidableEq α] {S : Finset α} {w : α → κ → ℝ} {l : α → ℝ} {M : ℝ}

theorem bessel (hw : ∀ i ∈ S, ∀ j ∈ S, w i ⬝ᵥ w j = if i = j then l i else 0)
    (hl : ∀ i ∈ S, l i ≤ M) (hM : 0 < M) (b : κ → ℝ) :
    ∑ i ∈ S, (w i ⬝ᵥ b)^2 ≤ M * (b ⬝ᵥ b) := by
  let y := ∑ i ∈ S, (w i ⬝ᵥ b) • w i
  have hy : y ⬝ᵥ b = ∑ i ∈ S, (w i ⬝ᵥ b)^2 := by
    simp only [y,sum_dotProduct,smul_dotProduct,smul_eq_mul,sq]
  have hyy : y ⬝ᵥ y = ∑ i ∈ S, (w i ⬝ᵥ b)^2 * l i := by
    simp only [y,sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [hw j hj i hi]]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',hi,ite_true]
    ring
  have hle : y ⬝ᵥ y ≤ M * ∑ i ∈ S, (w i ⬝ᵥ b)^2 := by
    rw [hyy,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hl i hi) (sq_nonneg _)
  have h := dot_self_nonneg (M • b - y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h
  rw [dotProduct_comm b y,hy] at h
  refine le_of_mul_le_mul_left ?_ hM
  linarith only [h,hle]

end Bessel

section Tail

variable [DecidableEq α] {S : Finset α} {v : α → ι → ℝ} {l : α → ℝ} {s c : ℝ}
  {F G : Matrix ι κ ℝ}

/-- The sum of Schmidt weights below `s²` is paid by the distance to `F`
and by `s` times the nuclear size of `F`. -/
theorem tail_le (hv : ∀ i ∈ S, ∀ j ∈ S, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hw : ∀ i ∈ S, ∀ j ∈ S, (v i ᵥ* G) ⬝ᵥ (v j ᵥ* G) = if i = j then l i else 0)
    (hl : ∀ i ∈ S, l i ≤ s^2) (hs : 0 < s) (hF : Nuclear F c) :
    ∑ i ∈ S, l i ≤ pair (G - F) (G - F) + 2 * (s * c) := by
  let W : Matrix ι κ ℝ := ∑ i ∈ S, vecMulVec (v i) (v i ᵥ* G)
  have hW (K : Matrix ι κ ℝ) : pair W K = ∑ i ∈ S, (v i ᵥ* G) ⬝ᵥ (v i ᵥ* K) := by
    simp only [pair,W,Matrix.sum_apply,vecMulVec_apply,Finset.sum_mul]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = _ * ∑ k, v i k * K k j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hg : pair W G = ∑ i ∈ S, l i := by
    rw [hW]
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi i hi,ite_eq_left rfl]
  have hvW (i : α) (hi : i ∈ S) : v i ᵥ* W = v i ᵥ* G := by
    simp only [W,vecMul_sum,vecMul_vecMulVec]
    rw [Finset.sum_congr rfl fun j hj => by rw [hv i hi j hj]]
    simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,hi,ite_true]
  have hww : pair W W = ∑ i ∈ S, l i := by
    rw [hW,← hg,hW]
    exact Finset.sum_congr rfl fun i hi => by rw [hvW i hi]
  have hc : Contraction (s⁻¹ • W) := by
    intro a b
    have hb := bessel hw hl (sq_pos_of_pos hs) b
    have ha := bessel hv (fun _ _ => le_rfl) one_pos a
    have he : a ⬝ᵥ (s⁻¹ • W) *ᵥ b = s⁻¹ * ∑ i ∈ S, (v i ⬝ᵥ a) * ((v i ᵥ* G) ⬝ᵥ b) := by
      simp only [W,smul_mulVec,sum_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_sum,
        smul_eq_mul]
      refine congrArg (s⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [op_smul_eq_smul,smul_eq_mul]
      rw [dotProduct_comm a,mul_comm]
    rw [he,mul_pow]
    have hq := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => v i ⬝ᵥ a) (fun i => (v i ᵥ* G) ⬝ᵥ b)
    rw [one_mul] at ha
    calc
      _ ≤ (s⁻¹)^2 * ((a ⬝ᵥ a) * (s^2 * (b ⬝ᵥ b))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) (sq_nonneg _)
        exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (dot_self_nonneg a)
      _ = _ := by
        field_simp
  have hf := hF _ hc
  rw [pair_smul_left,inv_mul_le_iff₀ hs] at hf
  have hy := pair_young W (G - F)
  rw [pair_sub_right,hg,hww] at hy
  linarith only [hf,hy]

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
