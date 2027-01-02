module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Estimate

/-! The measured border separates the two fixed point colors. All near-channel times obey the same estimate for weights sufficiently close to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

variable [CompleteSpace H] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
    (h : Channel t f g D e q) (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ)
    (hi : ∀ w, N (g (e w)) = 0 → w = 0) (k : ℕ)

include h hp hi

theorem stability :
    ∃ C ≥ (1:ℝ), ∃ γ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ γ ∈ Set.Icc γ₀ 1,
      Laurent.Bound (offset k) (kernel t f g D e N) γ C := by
  obtain ⟨ρ,hr,hs⟩ := choose_rate h N k
  exact Laurent.estimate _ _ hr hs (unique h hp hi k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
