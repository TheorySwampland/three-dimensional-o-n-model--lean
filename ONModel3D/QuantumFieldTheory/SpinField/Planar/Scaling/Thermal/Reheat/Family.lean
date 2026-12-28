module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactness of the full family of vanishing-mass heated limits in
axial units. A second limit is realized by choosing one lattice point
from each sequence, with all three scale errors tending to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band)
open TopologicalSpace

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}

theorem Growth.closed_limit (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) {Y : ℕ → FieldLaw 2} (hY : ∀ i, Y i ∈ family S)
    (hl : Tendsto Y atTop (𝓝 P)) : P ∈ family S := by
  change ∀ i, ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z (Y i) at hY
  choose b a z hr using hY
  let X i j := law (XY.freeState (b i j)) S (fun _ => z i j) (a i j)
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i) : ∀ᶠ j in atTop, Upper (X i j) D :=
    eventually_upper hS (hr i).field hD (hb _ _ _ _ (hr i))
  obtain ⟨good, hok, hd⟩ := Upper.diagonal hu (fun i => (hr i).field.1) hl
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j, good i j ∧ (a i j).val ≤ ε i ∧
      |(a i j).val⁻¹ * m (b i j)| ≤ ε i ∧
      dist ((z i j).val ^ 2 * axial (XY.freeState (b i j)) (meshRadius (a i j))) 1 ≤ ε i := by
    have hε : 0 < ε i := by unfold ε; positivity
    have hm := (hr i).mass.abs
    rw [abs_zero] at hm
    exact ((hok i).and ((Tendsto.eventually_le_const hε (hr i).fine).and
      ((hm.eventually_le_const hε).and
        ((tendsto_iff_dist_tendsto_zero.mp (hr i).unit).eventually_le_const hε)))).exists
  choose v hv ha hm ht using hs
  refine ⟨fun i => b i (v i), fun i => a i (v i), fun i => z i (v i), ?_, ?_, ?_, hd v hv⟩
  · exact squeeze_zero (fun _ => (a _ _).property.le) ha he
  · exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (hm i)) he
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ht he)

theorem Growth.compact_limit (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) {Y : ℕ → FieldLaw 2} (hY : ∀ i, Y i ∈ family S) :
    ∃ P ∈ family S, ∃ k : ℕ → ℕ, StrictMono k ∧ HasFieldLimit atTop (Y ∘ k) P := by
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i) : Upper (Y i) D := by
    obtain ⟨b, a, z, h⟩ := hY i
    exact upper_of_box hS h.field hD (hb _ _ _ _ h)
  obtain ⟨k, P, hk, hl⟩ := Upper.extract hu
  exact ⟨P, hg.closed_limit hη hc hS (Y := Y ∘ k) (fun i => hY _) hl.1, k, hk, hl⟩

/-- The Hermite coordinates allow us to deduce actual compactness
without imposing a metric on the ambient strong dual. -/
theorem Growth.compact_family (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) : IsCompact (family S) := by
  have hs : IsSeqCompact (family S) := by
    intro Y hY
    obtain ⟨P, hP, k, hk, hl⟩ := hg.compact_limit hη hc hS hY
    exact ⟨P, hP, k, hk, hl.1⟩
  let Z := ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ)
  let f : FieldLaw 2 → Z := fun W => W.map OrderedPhase.fieldCoordinates
  have hf : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  let := metrizableSpaceMetric Z
  have : Nonempty (FieldLaw 2) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  let r := Function.invFun f
  have hr : Function.LeftInverse r f := Function.leftInverse_invFun hi
  have he (z : ↥(f '' family S)) : r z.val ∈ family S ∧ f (r z.val) = z.val := by
    rcases z with ⟨_, Y, hY, rfl⟩
    exact ⟨by simpa only [hr Y], by simp only [hr Y]⟩
  have hcont : ContinuousOn r (f '' family S) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u z hu
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨W, _, k, hk, hW⟩ := hs (x := fun i => r (u (a i)).val)
      (fun i => (he _).1)
    have hw : W = r z.val := by
      refine hi (tendsto_nhds_unique ((hf.tendsto W).comp hW) ?_)
      simpa only [Function.comp_def, (he _).2] using
        (tendsto_subtype_rng.mp hu).comp (ha.comp hk.tendsto_atTop)
    subst W
    exact ⟨k, hW⟩
  exact hr.image_image (family S) ▸ (hs.image hf.seqContinuous).isCompact.image_of_continuousOn hcont

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
