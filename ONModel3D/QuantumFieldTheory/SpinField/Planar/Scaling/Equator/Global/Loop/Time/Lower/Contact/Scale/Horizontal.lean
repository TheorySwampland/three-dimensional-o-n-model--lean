module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Space
public import UniqueCFT.Entropy.Pulse.FlatSeam
import UniqueCFT.Geometry.Pulse.Dilation

/-! Horizontal seam removal in the length unit of a physical disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Real UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.Pulse
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H}

private theorem develop_smul (s : ℝ) (A : Set ℂ) :
    exp s • develop A = develop (exp s • A) := by
  have hs := (exp_pos s).ne'
  have hA : (fun z : ℂ => exp s • z) ⁻¹' (exp s • A) = A := by
    ext z
    exact smul_mem_smul_set_iff₀ hs A z
  simpa only [hA,image_smul] using develop_image_preimage hs (exp s • A)

/-- Removing a horizontal seam commutes with a change of length unit. -/
theorem horizontal (h : HorizontalRemoval N) (s : ℝ) : HorizontalRemoval (units N s) := by
  intro t A T hA hlocal
  have hs := (exp_pos s).ne'
  rw [alg,develop_smul]
  apply h (exp s*t) _ _ (hA.smul₀ hs)
  rintro _ ⟨z,hz,rfl⟩ hne
  have hne' : z.im ≠ t := by
    intro he
    exact hne (by rw [Complex.smul_im,smul_eq_mul,he])
  obtain ⟨U,hU,hzU,hle⟩ := hlocal z hz hne'
  have hp : UniqueCFT.Geometry.Pulse.plane (exp s • z) =
      exp s • UniqueCFT.Geometry.Pulse.plane z := by
    simp only [UniqueCFT.Geometry.Pulse.plane,Complex.smul_re,Complex.smul_im,
      Prod.smul_mk,smul_eq_mul]
  exact ⟨exp s • U,hU.smul₀ hs,hp.symm ▸ smul_mem_smul_set hzU,hle⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
