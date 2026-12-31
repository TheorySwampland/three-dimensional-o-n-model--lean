module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Implementation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result

/-! Orthogonal covariance of the conditional charge, including
orientation reversing motions, on the physical source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem law (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hu : ∀ T, ‖ξ T‖ = 1) : Law G ξ := by
  intro T Q A B C ha hb hc hA hB hC hs
  obtain ⟨f,hf⟩ := hs.chart ((hA.union hB).union hC)
  obtain ⟨U,_,hx,hm⟩ := hf.implement hr hl
  have he : A ⊆ A ∪ B ∪ C := Set.subset_union_left.trans Set.subset_union_left
  have hg : B ⊆ A ∪ B ∪ C := Set.subset_union_right.trans Set.subset_union_left
  have hd : C ⊆ A ∪ B ∪ C := Set.subset_union_right
  dsimp only
  rw [hf.image he,hf.image hg,hf.image hd,← hm _ he ha,← hm _ hg hb,← hm _ hd hc,
    chargeAt_fixed U (hu T) (hx T)]

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Law G ξ) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact law
    (Disk.rotations hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY)
    (Disk.Rotation.line hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY)
    (fun _ => Sphere.vector_norm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
