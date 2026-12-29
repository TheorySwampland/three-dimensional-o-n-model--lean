module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Space
public import UniqueCFT.Entropy.Pulse.Propagation
import UniqueCFT.Geometry.Pulse.Dilation

/-! Spacelike propagation in the length unit of a physical disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Real UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.Pulse
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H}

private def scaledSlice (s : ℝ) (f : Slice) : Slice where
  height z := exp s * f.height ((exp s)⁻¹ • z)
  speed := f.speed
  strict := f.strict
  lip := LipschitzWith.of_dist_le_mul fun z w => by
    have hs := exp_pos s
    calc
      _ = exp s * dist (f.height ((exp s)⁻¹ • z)) (f.height ((exp s)⁻¹ • w)) := by
        simpa only [smul_eq_mul,Real.norm_of_nonneg hs.le] using
          dist_smul₀ (exp s) (f.height ((exp s)⁻¹ • z)) (f.height ((exp s)⁻¹ • w))
      _ ≤ exp s * ((f.speed : ℝ) * dist ((exp s)⁻¹ • z) ((exp s)⁻¹ • w)) :=
        mul_le_mul_of_nonneg_left (f.lip.dist_le_mul _ _) hs.le
      _ = _ := by
        rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        field_simp

private theorem scaledSlice_graph (s : ℝ) (f : Slice) (p : Point) :
    exp s • p ∈ (scaledSlice s f).graph ↔ p ∈ f.graph := by
  change exp s * f.height ((exp s)⁻¹ • position (exp s • p)) = time (exp s • p) ↔ _
  rw [position_smul,time_smul,inv_smul_smul₀ (exp_pos s).ne']
  exact ⟨mul_left_cancel₀ (exp_pos s).ne',congrArg (exp s * ·)⟩

/-- Dilating both the graph and its open causal neighborhoods preserves
spacelike propagation. -/
theorem propagates (h : Propagates N) (s : ℝ) : Propagates (units N s) := by
  intro f U V hU hV hshadow
  have hs := (exp_pos s).ne'
  rw [alg,alg]
  apply h (scaledSlice s f) _ _ (hU.smul₀ hs) (hV.smul₀ hs)
  rintro _ ⟨p,hp,rfl⟩ q hq hn
  let v := (exp s)⁻¹ • q
  have hv : exp s • v = q := smul_inv_smul₀ hs q
  have hg := (scaledSlice_graph s f v).mp (hv.symm ▸ hq)
  have hd : ¬ spacelike p v := fun hd => hn (hv ▸ (spacelike_iff s p v).mpr hd)
  exact hv ▸ smul_mem_smul_set (hshadow p hp v hg hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
