module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import Mathlib.Tactic.FieldSimp

/-! Against one wall test we can compare the clipped score directly
with its posterior mean. Only the local record needs a support bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Mesh.Height.Variation
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis} {A : Finset Site} {L : ℝ}

private theorem copied (hx : WallTest r X) (σ : SpinConfiguration 2) :
    X (copyWall r (read (cubeWall r) σ)) = X σ := by
  refine hx.support fun j hj => ?_
  rw [copyWall,fillRegion,dite_eq_left (show j ∈ cubeWall r from hj)]
  rfl

/-- The whole wall can be used as the second endpoint of the variation estimate. -/
theorem clipped_contrast (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (ha : DependsOn (record S V i b) (A : Set Site)) (hx : WallTest r X) (hL : 0 < L) :
    (∫ p, (Trim.clip L (rawScore S V i b p) - clipMean (scoreLaw ν S V i b) L p) * X p.1
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ L * Endpoint.tv ν S A (cubeWall r) := by
  let f (z : State I r) (σ : SpinConfiguration 2) :=
    Trim.clip L (score S V z.1 i b σ) * X (copyWall r z.2) / L
  have hf : Gap.Report.Test (Function.uncurry f) 1 := by
    constructor
    · exact (((clip_test hL.le).1.comp ((measurable_raw_test hS hV i b).comp
        (measurable_snd.prodMk measurable_fst.fst))).mul
        (hx.measurable.comp ((measurable_copyWall r).comp measurable_fst.snd))).div_const L
    · rintro ⟨z,σ⟩
      change |f z σ| ≤ _
      unfold f
      rw [abs_div,abs_mul,abs_of_pos hL,div_le_iff₀ hL,one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx.unit _)).trans ((clip_test hL.le).2 _)
  have hs (z : State I r) : DependsOn (f z) (A : Set Site) := by
    intro σ τ he
    have h : score S V z.1 i b σ = score S V z.1 i b τ :=
      congrArg (readScore fun j => z.1 (i,j)) (ha he)
    simp only [f,h]
  have h := wall_compare hν hS hf hs
  rw [integral_sub ((conditional_test hS hf).integrable _) ((unconditional_test ν hS hf).integrable _),
    conditional_identity hν hS hf] at h
  have hi : Integrable (fun p => f (state r S p) p.1) (ν.toMeasure.prod (Grid.noise I)) :=
    (hf.comp ((measurable_state r hS).prodMk measurable_fst)).integrable _
  rw [← integral_sub hi ((unconditional_test ν hS hf).integrable _)] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hL.le)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have he : clipMean (scoreLaw ν S V i b) L p =
      ∫ σ, Trim.clip L (score S V (output S p) i b σ) ∂post ν S (output S p) := by
    unfold clipMean scoreLaw image
    rw [integral_map (measurable_score hS hV _ _ _).aemeasurable
      (clip_test hL.le).1.aestronglyMeasurable]
    rfl
  simp only [he,unconditional,f,state,copied hx,integral_div,integral_mul_const]
  change (Trim.clip L (score S V (output S p) i b p.1) - _) * _ = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
