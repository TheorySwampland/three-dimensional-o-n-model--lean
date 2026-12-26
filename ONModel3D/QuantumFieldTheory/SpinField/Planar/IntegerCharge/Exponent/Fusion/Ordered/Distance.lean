module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance

/-! All cross distances between shells with a scale gap lie in
one annulus determined by the outer scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open QFTInfra.Foundation Estimate
open Quad (d d_triangle d_symm)

variable {H p s : ℝ} {P T : Pair}

theorem between (hP : Shell H p P) (hT : Shell H s T) (hps : Gap H p s)
    {x y : Point 2} (hx : x ∈ ends P) (hy : y ∈ ends T) :
    cut H s ≤ d x y ∧ d x y ≤ spread H * cut H s := by
  have hH := zero_lt_one.trans_le hP.base
  have hx' := (hP.band x hx).2
  obtain ⟨hl,hu⟩ := hT.band y hy
  constructor
  · have hnear : H*p ≤ cut H s := by
      rw [cut, le_div_iff₀ (mul_pos zero_lt_two hH)]
      unfold Gap at hps
      linarith only [hps, mul_nonneg (sq_nonneg H) hP.pos.le]
    have he : s/H = 2 * cut H s := by
      unfold cut
      field_simp
    linarith only [hx', hl, hnear, he, d_triangle 0 y x]
  · have he : spread H * cut H s = 2 * (H*s) := by
      unfold spread cut
      field_simp
      ring
    refine (d_triangle x y 0).trans ?_
    rw [he, two_mul, d_symm x 0]
    exact add_le_add (hx'.trans (mul_le_mul_of_nonneg_left (hps.le hP.base hP.pos) hH.le)) hu

theorem clear (hP : Shell H p P) (hT : Shell H s T) (hps : Gap H p s) :
    Clear (cut H s) P T := by
  have hd {x y : Point 2} (hx : x ∈ ends P) (hy : y ∈ ends T) : cut H s ≤ d x y :=
    (between hP hT hps hx hy).1
  exact ⟨hd (by simp [ends]) (by simp [ends]), hd (by simp [ends]) (by simp [ends]),
    hd (by simp [ends]) (by simp [ends]), hd (by simp [ends]) (by simp [ends])⟩

theorem apart (hP : Shell H p P) (hT : Shell H s T) (hps : Gap H p s) :
    Quad.Cross P.1 P.2 T.1 T.2 :=
  (clear hP hT hps).cross (cut_pos hP.base hT.pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
