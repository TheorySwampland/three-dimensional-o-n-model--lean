module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Observable
import Mathlib.Tactic.Positivity

/-! A test supported on a fixed compact set acts on every spin
configuration through one bounded linear operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network.Table (Label)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame} {X Y : E → Observable}

open Source.Insertion (field_measurable point_measurable point_le)
open BoundedContinuousFunction

variable {K : Set (Point 2)} [CompactSpace K]

theorem field_operator (hρ : 0 < F.ρ) (hk : IsCompact K) :
    ∃ T : C(K,ℝ) →L[ℝ] Ambient, ∀ (f : Point 2 → ℝ) (h : Continuous f),
      (∀ x ∉ K, f x = 0) →
      ∀ σ : Spin, T ⟨fun x => f x.val,h.comp continuous_subtypeVal⟩ (Label.of σ) = F.field f σ := by
  let μ : Measure K := volume.comap (Subtype.val : K → Point 2)
  have : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap'
    volume continuous_subtypeVal (MeasurableEmbedding.subtypeVal hk.measurableSet)
  have hm : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  let Y (g : C(K,ℝ)) (σ : Spin) (x : K) := g x * F.point x.val σ
  let C := (amp F.ν F.t)⁻¹
  have hb (g : C(K,ℝ)) (σ : Spin) (x : K) : ‖Y g σ x‖ ≤ ‖g‖ * C := by
    have h := point_le hρ x.val σ
    rw [← Real.norm_eq_abs] at h
    exact (norm_mul_le ..).trans (mul_le_mul (g.norm_coe_le_norm _) h
      (norm_nonneg _) (norm_nonneg _))
  have hi (g : C(K,ℝ)) (σ : Spin) : Integrable (Y g σ) μ := by
    have he := Measurable.of_uncurry_right (f := F.point) (y := σ) (point_measurable F)
    exact Integrable.of_bound (g.continuous.measurable.mul
      (he.comp measurable_subtypeVal)).aestronglyMeasurable _
      (.of_forall (hb g σ))
  let M := μ.real Set.univ * C
  have hu (g : C(K,ℝ)) (σ : Spin) : ‖∫ x, Y g σ x ∂μ‖ ≤ M * ‖g‖ := by
    refine (norm_integral_le_of_norm_le (integrable_const (μ := μ) (‖g‖*C))
      (.of_forall (hb g σ))).trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_comm ‖g‖,← mul_assoc]
  let A (g : C(K,ℝ)) : Ambient := ofNormedAddCommGroupDiscrete
    (fun σ : Label Spin => ∫ x, Y g σ.val x ∂μ) (M * ‖g‖) (fun σ => hu g σ.val)
  have hM : 0 ≤ M := mul_nonneg measureReal_nonneg (inv_nonneg.mpr
    (Equator.Quiet.Profile.amp_pos ..).le)
  let T : C(K,ℝ) →ₗ[ℝ] Ambient :=
    { toFun := A
      map_add' := fun f g => by
        apply BoundedContinuousFunction.ext
        intro σ
        change ∫ x, Y (f+g) σ.val x ∂μ = _
        simp only [Y,ContinuousMap.add_apply,add_mul]
        exact integral_add (hi f σ.val) (hi g σ.val)
      map_smul' := fun r f => by
        apply BoundedContinuousFunction.ext
        intro σ
        change ∫ x, Y (r • f) σ.val x ∂μ = r * ∫ x, Y f σ.val x ∂μ
        simp only [Y,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul] }
  refine ⟨T.mkContinuous M (fun g => (BoundedContinuousFunction.norm_le (f := T g)
    (mul_nonneg hM (norm_nonneg g))).mpr (fun σ => hu g σ.val)),?_⟩
  intro f h hs σ
  refine (integral_subtype_comap (μ := volume) hk.measurableSet
    (fun x => f x * F.point x σ)).trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs x hx,zero_mul]

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
