module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Geometry

/-! The fixed ball avoids the pole and is stable under inversion.
Thus its nonnegative windows remain admissible after the change of tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision QFTInfra.Foundation
open UniqueCFT.Kelvin (Good)

variable {h r δ : ℝ} {T : RealTest →ₗ[ℝ] RealTest} {f : RealTest} {A : Source}

theorem Shape.good (hs : Shape h r) (hf : Local.Inside (axialBall h r) f) : Good f :=
  ⟨hf.1.1, fun hx => hs.not_mem (hf.2 hx)⟩

theorem Acts.inside (ht : Acts δ T) (hs : Shape h r)
    (hf : Local.Inside (axialBall h r) f) : Local.Inside (axialBall h r) (T f) := by
  have hg := hs.good hf
  refine ⟨⟨(ht.good hg).1, fun x => ?_⟩, (ht.support hg).trans ?_⟩
  · rw [ht f hg x]
    exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hf.1.2 _)
  · rintro _ ⟨x, hx, rfl⟩
    exact hs.inv (hf.2 hx)

theorem Acts.supported (ht : Acts δ T) (hs : Shape h r)
    (ha : SupportedIn (axialBall h r) A) : SupportedIn (axialBall h r) (T ∘ A) := by
  intro i
  have hf := ht.inside hs (ha.inside i)
  exact ⟨hf.1.2, hf.1.1, hf.2⟩

theorem Acts.inverted (ht : Acts δ T) (hs : Shape h r)
    (ha : SupportedIn (axialBall h r) A) : Inverted δ A (T ∘ A) := by
  intro i x
  have hg := hs.good (ha.inside i)
  split
  · subst x
    exact image_eq_zero_of_notMem_tsupport (ht.good hg).2
  · exact ht _ hg x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
