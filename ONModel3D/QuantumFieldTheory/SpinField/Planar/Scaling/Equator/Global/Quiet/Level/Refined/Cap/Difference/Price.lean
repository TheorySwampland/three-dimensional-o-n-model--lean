module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Polar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The polarized price is small when either operator has small vacuum value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set
open Blend (Affine Prepared Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace fwdDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H} {F : H → ℝ} {P r t B : ℝ}
    {Y Z : H →L[ℂ] H} {n k : ℕ}

def Fits (Ω : H) (r B : ℝ) (Y : H →L[ℂ] H) := ‖Y Ω‖ ≤ B ∧ r^2*‖Y‖ ≤ B

theorem Fits.price (hy : Fits Ω r B Y) (hY : Y ∈ M.commutant)
    (hp : 0 ≤ P) (hf : Price M Ω F P r) :
    |F (Y Ω)| ≤ P * (B^2+B^2) := by
  refine (hf _ hY).trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [show r^4*‖Y‖^2 = (r^2*‖Y‖)^2 by ring]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hy.1 _) (pow_le_pow_left₀ (by positivity) hy.2 _)

omit [CompleteSpace H] in
theorem Fits.add {A : ℝ} (hy : Fits Ω r A Y) (hz : Fits Ω r B Z) :
    Fits Ω r (A+B) (Y+Z) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hy.1 hz.1),?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
    (by rw [mul_add]; exact add_le_add hy.2 hz.2)

omit [CompleteSpace H] in
theorem Fits.neg (hy : Fits Ω r B Y) : Fits Ω r B (-Y) := by
  simpa only [Fits,_root_.neg_apply,norm_neg] using hy

omit [CompleteSpace H] in
theorem Fits.smul (hy : Fits Ω r B Y) (ht : 0 < t) : Fits Ω r (t*B) ((t:ℂ) • Y) := by
  simp only [Fits,_root_.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  rw [mul_left_comm (r^2)]
  exact ⟨mul_le_mul_of_nonneg_left hy.1 ht.le,mul_le_mul_of_nonneg_left hy.2 ht.le⟩

theorem mixed (h : Affine M Ω F) (hf : Price M Ω F P r) (hp : 0 ≤ P)
    (hY : Y ∈ M.commutant) (hZ : Z ∈ M.commutant)
    (hy : Fits Ω r B Y) (hz : Fits Ω r (t*B) Z) (ht : 0 < t) :
    |pair F Ω Y Z| ≤ 4*P*(t*B^2) := by
  have hu : Prepared M Ω (Y Ω) := ⟨_,hY,rfl⟩
  have hv : Prepared M Ω (Z Ω) := ⟨_,hZ,rfl⟩
  have he := h.exchange (hu.add hv) (hu.sub hv) ht
  have hw : (t:ℂ) • Y ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have hs := (hz.add (hy.smul ht)).price (add_mem hZ hw) hp hf
  have hd := (hz.add (hy.smul ht).neg).price (add_mem hZ (neg_mem hw)) hp hf
  have h₁ := h.scale (hv.add (hu.smul (t:ℂ))) 2 (by norm_num)
  have h₂ := h.scale (hv.sub (hu.smul (t:ℂ))) 2 (by norm_num)
  rw [Complex.ofReal_ofNat,two_smul] at h₁ h₂
  rw [show Y Ω+Z Ω-(Y Ω-Z Ω)=Z Ω+Z Ω by abel,show Y Ω+Z Ω+(Y Ω-Z Ω)=Y Ω+Y Ω by abel,
    smul_add,show Z Ω+Z Ω+((t:ℂ) • Y Ω+(t:ℂ) • Y Ω)=
      Z Ω+(t:ℂ) • Y Ω+(Z Ω+(t:ℂ) • Y Ω) by abel,
    show Z Ω+Z Ω-((t:ℂ) • Y Ω+(t:ℂ) • Y Ω)=
      Z Ω-(t:ℂ) • Y Ω+(Z Ω-(t:ℂ) • Y Ω) by abel,h₁,h₂] at he
  change |F (Z Ω+(t:ℂ) • Y Ω)| ≤ _ at hs
  change |F (Z Ω+ -((t:ℂ) • Y Ω))| ≤ _ at hd
  rw [← sub_eq_add_neg] at hd
  unfold pair polar
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht]
  have hs' := abs_le.mp hs
  have hd' := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [he,hs'.1,hd'.2],by linarith only [he,hs'.2,hd'.1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
