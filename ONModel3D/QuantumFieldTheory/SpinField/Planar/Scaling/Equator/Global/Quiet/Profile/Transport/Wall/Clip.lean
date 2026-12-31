module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Estimate
import Mathlib.Tactic.FieldSimp

/-! Compare a bounded function of the local record and the entire
noisy table with its posterior mean, against an arbitrary exterior
wall test. The one magnetic output is allowed inside the clip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height Mesh.Height.Variation
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {S : I × Fin 2 → Observable} {A : Finset Site} {L K : ℝ}
    {F : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ}

private theorem copied (hx : WallTest r X) (σ : SpinConfiguration 2) :
    X (copyWall r (read (cubeWall r) σ)) = X σ := by
  refine hx.support fun j hj => ?_
  rw [copyWall,fillRegion,dite_eq_left (show j ∈ cubeWall r from hj)]
  rfl

theorem clipped (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hm : Measurable F)
    (ha : ∀ y, DependsOn (fun σ => F (σ,y)) (A : Set Site))
    (hx : WallTest r X) (hL : 0 < L) :
    (∫ p, (Trim.clip L (F (p.1,output S p)) - Posterior.sample ν S (Trim.clip L ∘ F) p) * X p.1
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ L * Endpoint.tv ν S A (cubeWall r) := by
  let f (z : State I r) (σ : SpinConfiguration 2) :=
    Trim.clip L (F (σ,z.1)) * X (copyWall r z.2) / L
  have hf : Gap.Report.Test (Function.uncurry f) 1 := by
    constructor
    · exact (((clip_test hL.le).1.comp (hm.comp (measurable_snd.prodMk measurable_fst.fst))).mul
        (hx.measurable.comp ((measurable_copyWall r).comp measurable_fst.snd))).div_const L
    · rintro ⟨z,σ⟩
      change |f z σ| ≤ _
      unfold f
      rw [abs_div,abs_mul,abs_of_pos hL,div_le_iff₀ hL,one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx.unit _)).trans ((clip_test hL.le).2 _)
  have hs (z : State I r) : DependsOn (f z) (A : Set Site) := by
    intro σ τ he
    have h : F (σ,z.1) = F (τ,z.1) := ha z.1 he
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
  simp only [Posterior.sample,posterior_eq_integral ν hS,Function.comp_apply,unconditional,
    f,state,copied hx,integral_div,integral_mul_const]
  change (_ - ∫ σ, Trim.clip L (F (σ,output S p)) ∂post ν S (output S p)) * _ = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
