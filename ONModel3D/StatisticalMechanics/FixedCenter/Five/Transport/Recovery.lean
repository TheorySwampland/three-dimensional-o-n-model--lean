module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Monotone
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Ring

/-! Interior points parametrize the graph. Inverting the slope on the compact set of
velocities gives a Lipschitz recovery of the source, so the interpolated law is
absolutely continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open scoped NNReal

variable {ι : Type*} [Fintype ι] {c : ℝ → ℝ} {s : ℝ} {g : (ι → ℝ) → ι → ℝ}
  {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- A Lipschitz extension to all positions of the velocity read by the cost. -/
structure ExtendsSpeed (π : Measure P) (c : ℝ → ℝ) (s : ℝ) (g : E → E) : Prop where
  lipschitz : ∃ L, LipschitzWith L g
  eq : ∀ z ∈ π.support, g (point s z) = speed c z

/-- Recover a point on the line by moving backwards by a multiple of the displacement. -/
def Smooth.recover (hc : Smooth c) (r : ℝ) (g : E → E) (w : E) : E :=
  w + r • (fun i => hc.inv (g w i))

theorem ExtendsSpeed.recover_fst (h : ExtendsSpeed π c s g) (hc : Smooth c)
    {z : P} (hz : z ∈ π.support) : hc.recover s g (point s z) = z.1 := by
  ext i
  rw [Smooth.recover, h.eq z hz]
  simp only [point, speed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc.inv_deriv]
  ring

theorem ExtendsSpeed.recover_snd (h : ExtendsSpeed π c s g) (hc : Smooth c)
    {z : P} (hz : z ∈ π.support) : hc.recover (s - 1) g (point s z) = z.2 := by
  ext i
  rw [Smooth.recover, h.eq z hz]
  simp only [point, speed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc.inv_deriv]
  ring

private theorem Smooth.inv_lipschitz (hc : Smooth c) (hπ : IsCompact π.support) :
    ∃ L, LipschitzOnWith L hc.inv (⋃ i, (fun z => speed c z i) '' π.support) := by
  have hK : IsCompact (⋃ i, (fun z => speed c z i) '' π.support) :=
    isCompact_iUnion fun i => hπ.image ((continuous_apply i).comp hc.continuous_speed)
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro v hv
  obtain ⟨i, z, _, rfl⟩ := mem_iUnion.mp hv
  obtain ⟨L, U, hU, hL⟩ :=
    (hc.hasStrictDerivAt_inv (z.1 i - z.2 i)).hasStrictFDerivAt.exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩

theorem ExtendsSpeed.lipschitz_recover (h : ExtendsSpeed π c s g) (hc : Smooth c)
    (hπ : IsCompact π.support) (r : ℝ) :
    ∃ L, LipschitzOnWith L (hc.recover r g) (point s '' π.support) := by
  obtain ⟨A, hA⟩ := hc.inv_lipschitz hπ
  obtain ⟨B, hB⟩ := h.lipschitz
  have hmem (w : E) (hw : w ∈ point s '' π.support) (i : ι) :
      g w i ∈ ⋃ j, (fun z => speed c z j) '' π.support := by
    obtain ⟨z, hz, rfl⟩ := hw
    rw [h.eq z hz]
    exact mem_iUnion.mpr ⟨i, z, hz, rfl⟩
  have hi : LipschitzOnWith (A * B) (fun w : E => fun i => hc.inv (g w i))
      (point s '' π.support) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw u hu =>
      (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact (hA.dist_le_mul _ (hmem w hw i) _ (hmem u hu i)).trans
      (mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ i).trans (hB.dist_le_mul w u)) A.coe_nonneg)
  exact ⟨_, LipschitzWith.id.lipschitzOnWith.add
    ((lipschitzWith_smul (β := E) r).lipschitzOnWith.comp hi (mapsTo_univ _ _))⟩

/-- Null sets of interpolated positions recover null sets of source positions. -/
private theorem image_null {T : E → E} {S : Set E} {L : ℝ≥0}
    (hl : LipschitzOnWith L T S) (hS : volume S = 0) : volume (T '' S) = 0 := by
  have h := hl.hausdorffMeasure_image_le (d := Fintype.card ι) (by positivity)
  rw [hausdorffMeasure_pi_real, hS, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

theorem ExtendsSpeed.absolutelyContinuous (h : ExtendsSpeed π c s g) (hc : Smooth c)
    (hπ : IsPlan μ ν π) (hμ : μ ≪ volume) (hK : IsCompact π.support) :
    π.map (point s) ≪ volume := by
  obtain ⟨L, hL⟩ := h.lipschitz_recover hc hK s
  refine Measure.AbsolutelyContinuous.mk fun S hS hnull => ?_
  let W := S ∩ point s '' π.support
  have hv : volume (hc.recover s g '' W) = 0 :=
    image_null (hL.mono inter_subset_right) (measure_mono_null inter_subset_left hnull)
  have hzero : ∀ᵐ x ∂μ, x ∉ hc.recover s g '' W :=
    compl_mem_ae_iff.mpr (hμ hv)
  rw [Measure.map_apply (continuous_point s).measurable hS, ← compl_mem_ae_iff]
  change ∀ᵐ z ∂π, point s z ∉ S
  filter_upwards [hπ.ae_fst hzero, Measure.support_mem_ae] with z hz hzs
  intro hz'
  exact hz ⟨point s z, ⟨hz', mem_image_of_mem _ hzs⟩, h.recover_fst hc hzs⟩

theorem ExtendsSpeed.ae_differentiableAt (h : ExtendsSpeed π c s g) (hc : Smooth c)
    (hπ : IsPlan μ ν π) (hμ : μ ≪ volume) (hK : IsCompact π.support) :
    ∀ᵐ z ∂π, DifferentiableAt ℝ g (point s z) :=
  ae_of_ae_map (continuous_point s).measurable.aemeasurable
    ((h.absolutelyContinuous hc hπ hμ hK).ae_le h.lipschitz.choose_spec.ae_differentiableAt)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
