module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.On
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Compress

/-! # Adjoint readings supported by the same microscopic patch -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Matrix Ultra UniqueCFT.Entropy

def dagger {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (X : operators E) : operators E :=
  ⟨fun i => star (X.val i),by
    obtain ⟨c,hc⟩ := X.property
    exact ⟨c,fun i => (norm_star _).trans_le (hc i)⟩⟩

theorem star_onRegion {α : Type*} [DecidableEq α] {s u : Finset α} (hs : s ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    star (Wave.onRegion hs M) = Wave.onRegion hs (star M) := by
  rw [Wave.onRegion,Wave.onRegion,← map_star]
  congr 1
  ext p q
  simp only [Matrix.star_apply,Matrix.of_apply,star_mul,Matrix.one_apply]
  by_cases h : Wave.rest s p = Wave.rest s q
  · simp [h]
  · simp [h,Ne.symm h]

theorem on_adjoint {V : Ultrafilter Index} {P : Patch} {X : operators Wave.Layer}
    (hX : Wave.On V P X) : Wave.On V P (dagger X) := by
  filter_upwards [hX] with p hp
  obtain ⟨hs,M,hM⟩ := hp
  refine ⟨hs,star M,?_⟩
  change star (X.val p) = _
  rw [hM,star_onRegion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
