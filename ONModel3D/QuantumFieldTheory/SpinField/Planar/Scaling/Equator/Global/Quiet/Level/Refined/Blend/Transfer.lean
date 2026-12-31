module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local state within ε of the vacuum costs order ε times
the price for controlled preparations. A vector comparison alone
would generally cost the square root of ε. -/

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

private theorem root_bound (h : Price M Ω F P r) (hp : 0 ≤ P)
    (hU : U ∈ M.commutant) (hn : ‖U‖ ≤ 1) (hr : r^2 ≤ ε)
    (hu : ‖U Ω‖^2 ≤ r^2*(3*ε)) : |F (U Ω)| ≤ P * (r^2*(4*ε)) := by
  refine (h U hU).trans (mul_le_mul_of_nonneg_left ?_ hp)
  have he := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hn (n := 2)) (by positivity : 0 ≤ r^4)
  linarith only [hu,he,mul_le_mul_of_nonneg_left hr (sq_nonneg r)]

theorem compressed (h : Affine M Ω F) (hc : Price M Ω F P r)
    (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (h₁ : ‖Y Ω‖ = 1) (hp : 0 ≤ P)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 < r) (hr' : r ≤ ε) (hy : ‖Y‖ * r ≤ ε)
    (hw : W ∈ M.commutant) (hg : Compression Ω Y ε (r^2) W) :
    |F ((Y*W) Ω) - F (W Ω)| ≤ 8*P*ε := by
  have hs := pow_pos hr 2
  have ht : r^2 ≤ ε := by linarith only [mul_le_mul_of_nonneg_left (hr'.trans he') hr.le,hr']
  obtain ⟨U,hU,hn,hu,hm⟩ := root hw hY hg hs.le (ht.trans he')
  obtain ⟨V,hV,hk,hv,hl⟩ := root hw (one_mem _) hg.identity hs.le (ht.trans he')
  obtain ⟨_,_,hu',hv'⟩ := weak hg hΩ h₁ he' hr hy
  have hu₀ := root_bound hc hp hU hn ht (hm.trans_le hu')
  have hv₀ := root_bound hc hp hV hk ht
    (hl.trans_le (hv'.trans (mul_le_mul_of_nonneg_left (by linarith only [he]) hs.le)))
  have hA : Prepared M Ω ((Y*W) Ω) := ⟨_,mul_mem hY hw,rfl⟩
  have hB : Prepared M Ω (W Ω) := ⟨_,hw,rfl⟩
  have hd := h.pair (hA.smul _) ⟨_,hU,rfl⟩ (hB.smul _) ⟨_,hV,rfl⟩
    (equal hw hY hU hV hu hv Ω)
  rw [h.scale hA r hr,h.scale hB r hr] at hd
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hs).mp <;>
    linarith only [hd,abs_le.mp hu₀,abs_le.mp hv₀]

theorem compare [Nontrivial H] (h : Affine M Ω F) (hc : Price M Ω F P r)
    (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (h₁ : ‖Y Ω‖ = 1) (hp : 0 ≤ P)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 < r) (hr' : r ≤ ε) (hy : ‖Y‖ * r ≤ ε)
    (hm : Close M Ω (Y Ω) ε) : |F (Y Ω) - F Ω| ≤ 40*P*ε := by
  have hl : r^2 ≤ r := by linarith only [mul_le_mul_of_nonneg_left (hr'.trans he') hr.le]
  have h₂ : r^2*‖Y‖ ≤ ε := (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
    ((mul_comm ..).trans_le hy)
  obtain ⟨W,hw,hg⟩ := compression hΩ hY he.le hm (pow_pos hr 2)
    (hl.trans (hr'.trans he'))
  obtain ⟨hu,hv,_,_⟩ := weak hg hΩ h₁ he' hr hy
  have ha := compressed h hc hΩ hY h₁ hp he he' hr hr' hy hw hg
  have h₃ : ‖Y*W‖ ≤ ‖Y‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hg.bound)
  have hb := variation h hc hp he he' hY (mul_mem hY hw) h₁ (hv.trans hy) h₂
    ((mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans h₂)
  have h₄ : r^2*‖(1:H →L[ℂ] H)‖ ≤ ε := by rw [CStarRing.norm_one,mul_one]; exact hl.trans hr'
  have hd := variation h hc hp he he' (one_mem _) hw hΩ (hu.trans hr') h₄
    ((mul_le_of_le_one_right (sq_nonneg _) hg.bound).trans (hl.trans hr'))
  rw [one_apply_eq_self] at hd
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
