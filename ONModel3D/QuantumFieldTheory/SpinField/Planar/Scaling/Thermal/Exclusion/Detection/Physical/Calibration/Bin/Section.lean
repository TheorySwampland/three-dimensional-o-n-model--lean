module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slot

/-! A measurable partition cuts an arbitrary measurable column
into orthogonal pieces. Joint measurability follows from the
contraction bound on each fixed rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical InnerProductSpace Topology
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk.Gibbs (Bin)
open Positive.Disk.Split (Mask Rim Core Outer Space Column Cells Nonnegative actual rim)
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint)
variable {h : ℕ} {S : Mask h} {I : Type} (u : Column S) (b : Bin S I)

def restrict (z : Outer S) (k : I) (v : Space S) : Space S :=
  ((Lp.memLp v).indicator (b.region_measurable z k).nullMeasurableSet).toLp _

theorem restrict_ae (z : Outer S) (k : I) (v : Space S) :
    ⇑(restrict b z k v) =ᵐ[prior (Core S)] (b.region z k).indicator v :=
  MemLp.coeFn_toLp _

theorem restrict_continuous (z : Outer S) (k : I) : Continuous (restrict b z k) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun v w => ?_).continuous
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (restrict b z k v) (restrict b z k w),Lp.coeFn_sub v w,
    restrict_ae b z k v,restrict_ae b z k w] with x hx hy hv hw
  rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hv,hw]
  by_cases h : x ∈ b.region z k <;> simp [h]

private theorem section_measurable (k : I) (v : Space S) :
    StronglyMeasurable (fun z => restrict b z k v) := by
  let g := fun p : Outer S × Positive.Config (Core S) => v p.2
  have hm : Measurable g := (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  have : MeasurableSpace.CountablyGenerated (Positive.Config (Core S)) := BorelSpace.countablyGenerated
  have : MeasureTheory.IsSeparable (prior (Core S)) := isSeparable_of_sigmaFinite _
  refine Positive.Disk.Gibbs.sections (μ := prior (Core S))
    (g := {p | b.label p = k}.indicator g) (hm.indicator (b.measurable k)) fun z => ?_
  refine (restrict_ae b z k v).trans (.of_forall fun x => ?_)
  by_cases hx : b.label (z,x) = k <;> simp [Bin.region,Set.indicator,g,hx]

def piece (z : Outer S) (k : I) : Space S := restrict b z k (u.wave z)

theorem piece_ae (z : Outer S) (k : I) :
    ⇑(piece u b z k) =ᵐ[prior (Core S)] (b.region z k).indicator (u.wave z) :=
  restrict_ae b z k _

theorem measurable [Fintype I] :
    AEStronglyMeasurable (piece u b) (prior (Rim S)) := by
  have : MeasurableSpace.CountablyGenerated (Positive.Config (Core S)) := BorelSpace.countablyGenerated
  have : MeasureTheory.IsSeparable (prior (Core S)) := isSeparable_of_sigmaFinite _
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Space S) := borel (Space S)
  have : BorelSpace (Space S) := ⟨rfl⟩
  refine AEMeasurable.aestronglyMeasurable (AEMeasurable.of_eval fun k => ?_)
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun v z => restrict b z k v) (fun z => restrict_continuous b z k)
    (fun v => (section_measurable b k v).measurable)
  exact hm.comp_aemeasurable (u.measurable.aemeasurable.prodMk aemeasurable_id)

theorem piece_le (z : Outer S) (k : I) : ‖piece u b z k‖ ≤ 1 := by
  refine le_trans ?_ (u.unit z).le
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [piece_ae u b z k] with x hx
  rw [hx]
  by_cases he : x ∈ b.region z k <;> simp [he]

theorem orthogonal (z : Outer S) (j k : I) (hne : j ≠ k) :
    ⟪piece u b z j,piece u b z k⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero ..)
  filter_upwards [piece_ae u b z j,piece_ae u b z k] with x hj hk
  rw [hj,hk]
  by_cases hx : x ∈ b.region z j
  · have hy : x ∉ b.region z k :=
      fun he => hne ((show b.label (z,x) = j from hx).symm.trans he)
    rw [Set.indicator_of_notMem hy,inner_zero_right]
  rw [Set.indicator_of_notMem hx,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
