module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
public import UniqueCFT.Entropy.PlaneRestriction

/-! The ordered core, ring and exterior registers can be read in the
full-plane coordinate system without changing norm bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix UniqueCFT.Entropy Loop.Time.Light
open scoped Matrix.Norms.L2Operator

theorem norm_reindex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (L : Matrix A A ℂ) :
    ‖Matrix.reindex e e L‖ = ‖L‖ := by
  change ‖L.submatrix e.symm e.symm‖ = ‖L‖
  rw [← l2_opNorm_toEuclideanCLM,← Wave.conjugate_reindex]
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm.symm
  let f := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) L
  change ‖F.conjStarAlgEquiv f‖ = ‖f‖
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,F.norm_map,← F.symm.norm_map z]
    exact f.le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (F.conjStarAlgEquiv f)) fun z => ?_
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,F.symm_apply_apply,F.norm_map]
      using (F.conjStarAlgEquiv f).le_opNorm (F z)

variable {α : Type*} [DecidableEq α] {s S D : Finset α}
local notation "Pattern" => UniqueCFT.Entropy.Pattern

def regionCoordinates (hs : s ⊆ S) (hS : S ⊆ D) :
    Pattern D ≃ (Pattern s × Pattern (S \ s)) × Pattern (D \ S) :=
  (Mutual.subsetSplit hS).trans ((Mutual.subsetSplit hs).prodCongr (Equiv.refl _))

theorem onRegion_reindexed (hs : s ⊆ S) (hS : S ⊆ D)
    (L : Matrix (Pattern s × Pattern (S \ s)) (Pattern s × Pattern (S \ s)) ℂ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regionCoordinates hs hS).symm).conjStarAlgEquiv
        (Wave.rows (Pattern (D \ S)) L) =
      Wave.onRegion hS (Matrix.reindex (Mutual.subsetSplit hs).symm (Mutual.subsetSplit hs).symm L) :=
  Wave.conjugate_reindex (regionCoordinates hs hS) _

theorem onRegion_action_norm (hs : s ⊆ S) (hS : S ⊆ D)
    (L : Matrix (Pattern s × Pattern (S \ s)) (Pattern s × Pattern (S \ s)) ℂ)
    (p : Matrix (Pattern s × Pattern (S \ s)) (Pattern (D \ S)) ℝ)
    {ψ : EuclideanSpace ℂ (Pattern D)}
    (hψ : ∀ w, ψ w =
      (Real.sqrt (p (regionCoordinates hs hS w).1 (regionCoordinates hs hS w).2) : ℂ)) :
    let v := Wave.embed (p.map fun z => (Real.sqrt z : ℂ))
    ‖ψ - Wave.onRegion hS
        (Matrix.reindex (Mutual.subsetSplit hs).symm (Mutual.subsetSplit hs).symm L) ψ‖ =
      ‖v - Wave.rows (Pattern (D \ S)) L v‖ := by
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regionCoordinates hs hS).symm
  let v := Wave.embed (p.map fun z => (Real.sqrt z : ℂ))
  have hv : F v = ψ := by
    ext w
    exact (hψ w).symm
  change ‖ψ - Wave.onRegion hS _ ψ‖ = ‖v - Wave.rows (Pattern (D \ S)) L v‖
  rw [← onRegion_reindexed hs hS L]
  change ‖ψ - F.conjStarAlgEquiv (Wave.rows (Pattern (D \ S)) L) ψ‖ = _
  rw [← hv,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,F.symm_apply_apply,
    ← map_sub,F.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
