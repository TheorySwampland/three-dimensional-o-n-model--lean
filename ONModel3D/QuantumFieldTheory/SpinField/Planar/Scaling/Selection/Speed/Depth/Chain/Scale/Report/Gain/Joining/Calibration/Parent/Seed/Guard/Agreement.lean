module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample

/-! The Gram matrix and its actual inverse depend only on the physical kernel, the exponent and the two common endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Raw

open Mark

variable {κ : Type} [Fintype κ] {F G : Frame κ}

theorem gram_ends (he : F.ends = G.ends) (L : Mark.Space ℝ →ₗ[ℝ] ℝ) :
    gram F L = gram G L := by
  cases F
  cases G
  dsimp only at he
  subst_vars
  rfl

variable {o : F.Tables} {o' : G.Tables} {s : Grade.Gain F o} {s' : Grade.Gain G o'}
    {b b' : Mark.Book κ} {μ μ' : Wide} {C A C' A' Δ Δ' : ℝ}

theorem dual_eq (p : Raw s b μ C A Δ) (q : Raw s' b' μ' C' A' Δ') (he : F.ends = G.ends)
    (hk : p.K = q.K) (hδ : p.δ = q.δ) : p.D = q.D := by
  have hi : Function.Injective (gram F p.L) :=
    LinearMap.injective_iff_surjective.mpr fun v => ⟨p.D v,p.right v⟩
  apply LinearMap.ext
  intro x
  apply hi
  rw [show gram F p.L (p.D x) = x from p.right x,gram_ends he]
  unfold L
  rw [hk,hδ,q.right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Raw
end
