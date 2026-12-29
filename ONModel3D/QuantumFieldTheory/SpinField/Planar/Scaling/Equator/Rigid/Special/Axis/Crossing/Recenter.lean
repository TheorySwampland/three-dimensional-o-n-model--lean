module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpacetimeShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Covariance
import UniqueCFT.Conformal.Modular.Covariance
import UniqueCFT.Geometry.Wedge.Dual
import Mathlib.Tactic.Ring

/-! Move the origin of an embedded real window. The new embedding
has the same localization, even without a translation law on the
original spectral subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set Margin
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion ofSpaceTime shifted conjugate isOpen_shifted)
open UniqueCFT.Modular (localSpace_covariant)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {σ : Measure EnergyPoint} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    {U : Motion E} {a : ℝ}

def recentered (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (U : Motion E) (a : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] E :=
  U.toLinearIsometry.comp (J.comp (timePhase (-a)))

omit [CompleteSpace E] in
theorem recentered_apply (x : Lp ℂ 2 σ) :
    recentered J U a (timePhase a x) = U (J x) := by
  change U (J (timePhase (-a) (timePhase a x))) = _
  congr 2
  apply Lp.ext
  filter_upwards [timePhase_apply (-a) (timePhase a x),timePhase_apply a x] with z hz he
  rw [hz,he,← mul_assoc,timePhaseSymbol,timePhaseSymbol,← Complex.exp_add,
    Complex.ofReal_neg,show Complex.I * -(a:ℂ) * z.1 + Complex.I * a * z.1 = 0 by ring,
    Complex.exp_zero,one_mul]

theorem InNet.recenter (hJ : InNet G J) (hΩ : U G.vacuum = G.vacuum)
    (hU : ∀ O : Region, IsOpen O →
      conjugate U (G.net.alg (shifted (ofSpaceTime a 0 0) O)) = G.net.alg O) :
    InNet G (recentered J U a) := by
  intro O ho f v hf hc hv hs
  let p : Turn.Event := (-a,0)
  let g := fun w => f (w - p)
  have hg : HasCompactSupport g := by
    unfold HasCompactSupport g
    rw [spacetime_translate_support]
    exact hc.isCompact.image (continuous_id.add continuous_const)
  have hi := localSpace_covariant U (G.net.alg (shifted (ofSpaceTime a 0 0) O))
    G.vacuum (J (timePhase (-a) v))
  rw [hU O ho,hΩ] at hi
  refine hi.mp (hJ _ (isOpen_shifted ho _) g _ (hf.comp (contDiff_id.sub contDiff_const)) hg ?_ ?_)
  · filter_upwards [timePhase_apply (-a) v,hv] with z hz he
    unfold g
    rw [hz,he,spacetime_transform_translate]
    congr 1
    simp [timePhaseSymbol,Boost.wave,Turn.origin,p,mul_assoc]
  · unfold g
    rw [spacetime_translate_support]
    rintro _ ⟨w,hw,rfl⟩
    have hloc : location 0 (w+p) + ofSpaceTime a 0 0 = location 0 w := by
      ext <;> simp [location,p,ofSpaceTime] <;> ring
    change location 0 (w+p) + ofSpaceTime a 0 0 ∈ O
    rw [hloc]
    exact hs hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
