module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Label

/-! Read the physical static border. The first component has its uncorrected template, and the second contains both rows of the actual normalization. -/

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

variable {κ : Type} [Fintype κ] [MeasurableSpace κ]
    (l : Fin 2 → κ → ℝ)

local notation "A₀" => κ → ℝ
local notation "B₀" => Fin 2 → ℝ
local notation "X₀" => (κ ⊕ Fin 2) → ℝ

def normal : (A₀) →L[ℝ] (B₀) :=
  ContinuousLinearMap.pi fun d => ∑ i, l d i • ContinuousLinearMap.proj i

omit [MeasurableSpace κ] in
theorem normal_apply (x : A₀) (d : Fin 2) :
    normal l x d = ∑ i, l d i * x i := by
  change (∑ i, l d i • (ContinuousLinearMap.proj i : (A₀) →L[ℝ] ℝ)) x = _
  rw [_root_.sum_apply]
  rfl

theorem border_pair (x : X₀) :
    pair (borderBase l x) = ((pair x).1,normal l (pair x).1) := by
  have he : border l 0 = borderBase l := by rw [border,map_zero,add_zero]
  rw [← he]
  refine Prod.ext (funext fun i => ?_) (funext fun d => ?_)
  · change border l 0 x (.inl i) = x (.inl i)
    simp [border_upper]
  change border l 0 x (.inr d) = normal l (pair x).1 d
  rw [border_lower,normal_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
