module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Polynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real polarization of the form on the prepared domain. -/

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

def polar (F : H → ℝ) (x y : H) := (F (x+y) - F (x-y))/4

theorem neg (h : Affine M Ω F) (hx : Prepared M Ω x) : F (-x) = F x := by
  have hy : Prepared M Ω (-x) := by simpa using hx.smul (-1)
  exact add_right_cancel (h.pair hy hx hx hx fun _ _ => by
    simp only [expect_apply,map_neg,inner_neg_left,inner_neg_right,neg_neg])

theorem diagonal (h : Affine M Ω F) (hx : Prepared M Ω x) : polar F x x = F x := by
  have hs := h.scale hx 2 (by norm_num)
  rw [Complex.ofReal_ofNat,two_smul] at hs
  rw [polar,sub_self,h.zero,hs]
  ring

theorem symmetry (h : Affine M Ω F) (hx : Prepared M Ω x) (hy : Prepared M Ω y) :
    polar F x y = polar F y x := by
  rw [polar,polar,add_comm x y,← neg h (hx.sub hy),neg_sub]

theorem parallelogram (h : Affine M Ω F) (hx : Prepared M Ω x) (hy : Prepared M Ω y) :
    F (x+y)+F (x-y) = 2*F x+2*F y := by
  have he := h.pair (hx.add hy) (hx.sub hy) (hx.smul (Real.sqrt 2 : ℂ))
    (hy.smul (Real.sqrt 2 : ℂ)) (by
      intro a _
      rw [Read.Mix.expect_smul,Read.Mix.expect_smul,← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num)]
      simp only [expect_apply,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
        inner_sub_right]
      push_cast
      ring)
  rw [h.scale hx _ (by positivity),h.scale hy _ (by positivity),Real.sq_sqrt (by norm_num)] at he
  exact he

theorem add_sub (h : Affine M Ω F)
    (hx : Prepared M Ω x) (hy : Prepared M Ω y) (hz : Prepared M Ω z) :
    polar F (x+y) z + polar F (x-y) z = 2*polar F x z := by
  have h₁ := parallelogram h (hx.add hz) hy
  have h₂ := parallelogram h (hx.sub hz) hy
  rw [show x+z+y = x+y+z by abel,show x+z-y = x-y+z by abel] at h₁
  rw [show x-z+y = x+y-z by abel,show x-z-y = x-y-z by abel] at h₂
  unfold polar
  linarith only [h₁,h₂]

theorem minus (h : Affine M Ω F)
    (hx : Prepared M Ω x) (hy : Prepared M Ω y) (hz : Prepared M Ω z) :
    polar F (x-y) z = polar F x z - polar F y z := by
  have h₁ := add_sub h hx hy hz
  have h₂ := add_sub h hy hx hz
  have h₃ : polar F (y-x) z = -polar F (x-y) z := by
    rw [symmetry h (hy.sub hx) hz,symmetry h (hx.sub hy) hz,polar,polar,
      show z+(y-x) = z-(x-y) by abel,show z-(y-x) = z+(x-y) by abel]
    ring
  rw [h₃,add_comm y x] at h₂
  linarith only [h₁,h₂]

def pair (F : H → ℝ) (Ω : H) (Y Z : H →L[ℂ] H) := polar F (Y Ω) (Z Ω)

theorem split (h : Affine M Ω F) : Split (pair F Ω) (M.commutant : Set (H →L[ℂ] H)) := by
  intro Y hY Z hZ U hU V hV
  have hy : Prepared M Ω (Y Ω) := ⟨_,hY,rfl⟩
  have hz : Prepared M Ω (Z Ω) := ⟨_,hZ,rfl⟩
  have hu : Prepared M Ω (U Ω) := ⟨_,hU,rfl⟩
  have hv : Prepared M Ω (V Ω) := ⟨_,hV,rfl⟩
  simp only [pair,_root_.sub_apply]
  rw [minus h hy hu hz,symmetry h hu (hz.sub hv),minus h hz hv hu,
    symmetry h hz hu,symmetry h hv hu]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
