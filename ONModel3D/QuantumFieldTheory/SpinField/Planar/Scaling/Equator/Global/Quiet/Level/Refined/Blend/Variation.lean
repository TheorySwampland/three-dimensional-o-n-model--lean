module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on diagonal preparations controls differences by a
second-order identity. The preparation cost only needs to be
small for the operators appearing in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Corner.Mix (Together)
open Read.Mix (expect_smul)
variable {U V : H →L[ℂ] H} {r P : ℝ} {F : H → ℝ}

def Prepared (M : VonNeumannAlgebra H) (Ω x : H) : Prop := ∃ A ∈ M.commutant, x = A Ω

structure Affine (M : VonNeumannAlgebra H) (Ω : H) (F : H → ℝ) : Prop where
  scale : ∀ {x}, Prepared M Ω x → ∀ a : ℝ, 0 < a → F ((a:ℂ) • x) = a^2*F x
  pair : ∀ {x y u v}, Prepared M Ω x → Prepared M Ω y → Prepared M Ω u → Prepared M Ω v →
    Together M x y u v → F x + F y = F u + F v

def Price (M : VonNeumannAlgebra H) (Ω : H) (F : H → ℝ) (P r : ℝ) : Prop :=
  ∀ A ∈ M.commutant, |F (A Ω)| ≤ P * (‖A Ω‖^2 + r^4*‖A‖^2)

theorem Prepared.add (h : Prepared M Ω x) (k : Prepared M Ω y) : Prepared M Ω (x+y) := by
  obtain ⟨A,hA,rfl⟩ := h
  obtain ⟨B,hB,rfl⟩ := k
  exact ⟨_,add_mem hA hB,rfl⟩

theorem Prepared.sub (h : Prepared M Ω x) (k : Prepared M Ω y) : Prepared M Ω (x-y) := by
  obtain ⟨A,hA,rfl⟩ := h
  obtain ⟨B,hB,rfl⟩ := k
  exact ⟨_,sub_mem hA hB,rfl⟩

theorem Prepared.smul (h : Prepared M Ω x) (c : ℂ) : Prepared M Ω (c • x) := by
  obtain ⟨A,hA,rfl⟩ := h
  exact ⟨_,M.commutant.toStarSubalgebra.smul_mem hA c,rfl⟩

theorem exchange (M : VonNeumannAlgebra H) (x y : H) (ht : 0 < t) :
    Together M (x-y+(t:ℂ) • (x+y)) (((Real.sqrt (4*t):ℝ):ℂ) • y)
      (x-y-(t:ℂ) • (x+y)) (((Real.sqrt (4*t):ℝ):ℂ) • x) := by
  intro a _
  rw [expect_smul,expect_smul,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simp only [expect_apply,map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  push_cast
  ring

theorem Affine.exchange (h : Affine M Ω F)
    (hx : Prepared M Ω x) (hy : Prepared M Ω y) (ht : 0 < t) :
    4*t*(F x-F y) = F (x-y+(t:ℂ) • (x+y)) - F (x-y-(t:ℂ) • (x+y)) := by
  have hu := (hx.add hy).smul (t:ℂ)
  have hv : 0 < Real.sqrt (4*t) := by positivity
  have he := h.pair ((hx.sub hy).add hu) (hy.smul _) ((hx.sub hy).sub hu) (hx.smul _)
    (Blend.exchange M x y ht)
  rw [h.scale hx _ hv,h.scale hy _ hv,Real.sq_sqrt (by positivity)] at he
  linarith only [he]

private theorem price (h : Price M Ω F P r) (hp : 0 ≤ P)
    (hY : Y ∈ M.commutant) (hs : ‖Y Ω‖ ≤ 4*ε) (hb : r^2*‖Y‖ ≤ 4*ε) :
    |F (Y Ω)| ≤ P * (32*ε^2) := by
  refine (h _ hY).trans (mul_le_mul_of_nonneg_left ?_ hp)
  have hm := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hn := pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hm,hn]

theorem variation (h : Affine M Ω F) (hc : Price M Ω F P r) (hp : 0 ≤ P)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hY : Y ∈ M.commutant) (hW : W ∈ M.commutant)
    (h₁ : ‖Y Ω‖ = 1) (h₂ : ‖Y Ω-W Ω‖ ≤ ε)
    (h₃ : r^2*‖Y‖ ≤ ε) (h₄ : r^2*‖W‖ ≤ ε) : |F (Y Ω)-F (W Ω)| ≤ 16*P*ε := by
  let A := Y-W
  let B := (ε:ℂ) • (Y+W)
  have ha : A ∈ M.commutant := sub_mem hY hW
  have hb : B ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem (add_mem hY hW) _
  have h₅ : ‖W Ω‖ ≤ 2 := by
    linarith only [h₁,h₂,he',norm_sub_norm_le (W Ω) (Y Ω),norm_sub_rev (W Ω) (Y Ω)]
  have h₆ : ‖A Ω‖ + ‖B Ω‖ ≤ 4*ε := by
    rw [show A Ω = Y Ω-W Ω from rfl,show B Ω = (ε:ℂ) • (Y Ω+W Ω) from rfl,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg he.le]
    linarith only [h₂,mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add h₁.le h₅)) he.le]
  have h₇ : r^2 * (‖A‖ + ‖B‖) ≤ 4*ε := by
    have hl : ‖B‖ ≤ ‖Y‖ + ‖W‖ := by
      rw [show B = (ε:ℂ) • (Y+W) from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg he.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) he').trans (norm_add_le ..)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (norm_sub_le Y W) hl) (sq_nonneg r),h₃,h₄]
  have hu := price hc hp (add_mem ha hb) ((norm_add_le (A Ω) (B Ω)).trans h₆)
    ((mul_le_mul_of_nonneg_left (norm_add_le A B) (sq_nonneg _)).trans h₇)
  have hv := price hc hp (sub_mem ha hb) ((norm_sub_le (A Ω) (B Ω)).trans h₆)
    ((mul_le_mul_of_nonneg_left (norm_sub_le A B) (sq_nonneg _)).trans h₇)
  have hs : 0 < 4*ε := by positivity
  apply (mul_le_mul_iff_right₀ hs).mp
  conv_lhs => rw [← abs_of_pos hs,← abs_mul,h.exchange ⟨_,hY,rfl⟩ ⟨_,hW,rfl⟩ he]
  change |(F ((A+B) Ω)-F ((A-B) Ω))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
