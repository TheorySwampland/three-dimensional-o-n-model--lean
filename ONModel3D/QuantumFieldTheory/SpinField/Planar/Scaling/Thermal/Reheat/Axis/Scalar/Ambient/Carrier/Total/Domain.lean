module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Slabs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Slice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Member

/-! The thermal contraction represents every functional measurable in the positive half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Letter Traces)
open Equator.Rigid.Special.Axis.MagneticNet (weighted_product_clip_limit complex_record_eq_zero)
open Equator.Rigid.Special.Axis.Divergence.Slice (increments_pos)
open NonGaussian.Charge.Truncation (clip)
open Surface.Lift (orderedSteps orderedSteps_zero observe_orderedSteps)
open Recovery.Plane (futureSpace)
open Recovery.Strong.Magnetic (info info_le evaluate Window)
open scoped ComplexConjugate

variable {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {u : Lp ℂ 2 Q.toMeasure} (hu : ∀ (k : ℕ) (b : Fin k → Letter) (d : Fin k → ℝ),
      (∀ i, 0 < d i) → Tendsto (fun n =>
        ⟪u,word hS hQ T (List.ofFn fun i => (d i,Surface.Lift.cut (b i) (Probe.level_pos n)))⟫_ℂ)
        atTop (𝓝 0))

include hu

private theorem ordered {k : ℕ} (b : Fin k → Letter) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    (∫ w, star (u w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let g (i : Fin k) (w : Field 2) :=
    T.read (b i).color (b i).level (b i).point.2 (move (Pi.single 0 (s i)) w)
  have hm (i : Fin k) : AEStronglyMeasurable (g i) Q.toMeasure :=
    (((T.measurable (b i).color (b i).level (b i).point.2).mono zeroRecord_le le_rfl).comp
      (Surface.stationary hS hQ (Pi.single 0 (s i))).measurable).aestronglyMeasurable
  have hG : MemLp (fun w => ∏ i, g i w) 2 Q.toMeasure := product_memLp hS hQ T b s
  have hlim := (weighted_product_clip_limit (Lp.memLp u) hm hG).comp Probe.level_top
  simp only [starRingEnd_apply] at hlim
  refine tendsto_nhds_unique_of_eventuallyEq hlim (hu k b (Probe.increments s)
    (increments_pos hs hmono)) ?_
  refine .of_forall fun n => ?_
  let U (i) := Surface.Lift.cut (b i) (Probe.level_pos n)
  change (∫ w, star (u w) * ((∏ i, clip ((n:ℝ)+1) (g i w) : ℝ) : ℂ) ∂Q.toMeasure) =
    ⟪u,word hS hQ T (List.ofFn fun i => (Probe.increments s i,U i))⟫_ℂ
  rw [← orderedSteps_zero]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [word_ae hS hQ T (orderedSteps 0 s U)] with w hw
  simp only [hw,observe_orderedSteps,RCLike.inner_apply,starRingEnd_apply]
  exact mul_comm _ _

private theorem raw (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    (∫ w, star (u w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let e := Tuple.sort s
  have ht : StrictMono (s ∘ e) := (Tuple.monotone_sort s).strictMono_of_injective (hi.comp e.injective)
  refine Eq.trans ?_ (ordered hu (b ∘ e) (s ∘ e) (fun i => hs _) ht)
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  exact congrArg (fun x : ℝ => star (u w) * (x:ℂ)) (Equiv.prod_comp e fun i =>
    T.read (b i).color (b i).level (b i).point.2 (move (Pi.single 0 (s i)) w)).symm

theorem projected_zero : u ∈ (futureSpace Q)ᗮ := by
  let : Fact (info Recovery.Plane.future ≤ inferInstanceAs (MeasurableSpace (Field 2))) :=
    ⟨info_le _⟩
  let v := (futureSpace Q).starProjection u
  have hmem : v ∈ futureSpace Q := ((futureSpace Q).orthogonalProjectionOnto u).property
  have hv : u - v ∈ (futureSpace Q)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  suffices h : v = 0 by rwa [h,sub_zero] at hv
  have hr := Reheat.family_regularLaw hS hQ
  refine complex_record_eq_zero hr (mem_lpMeas_iff_aestronglyMeasurable.mp hmem) fun g n => ?_
  let f (w : Field 2) := (((w g.val)^n : ℝ) : ℂ)
  have hf : MemLp f 2 Q.toMeasure :=
    Complex.ofRealCLM.comp_memLp' (Stress.Shear.Net.Law.memLp_power hr.products g.val n)
  let x := hf.toLp f
  have hx : x ∈ futureSpace Q := by
    have he := evaluate g.property.1 g.property.2
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((Complex.continuous_ofReal.measurable.comp (he.pow_const n)).aestronglyMeasurable.congr
        hf.coeFn_toLp.symm)
  have he (z : Lp ℂ 2 Q.toMeasure) :
      ⟪z,x⟫_ℂ = ∫ w, star (z w) * (((w g.val)^n : ℝ) : ℂ) ∂Q.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with w hw
    change x w = f w at hw
    simp only [hw,RCLike.inner_apply,starRingEnd_apply]
    exact mul_comm _ _
  have hh := Submodule.inner_left_of_mem_orthogonal hx hv
  rw [inner_sub_left,he,he,powers hS hQ T u (raw hu) g n,zero_sub,neg_eq_zero] at hh
  exact hh

omit hu in
/-- Every square-integrable functional of the future is in the domain on
which the projection represents the ordered magnetic readings. -/
theorem contains_future (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) :
    futureSpace Q ≤ future hS hQ T := by
  let K := future hS hQ T
  have hKK : Kᗮᗮ = K :=
    K.orthogonal_orthogonal_eq_closure.trans (future_closed hS hQ T).submodule_topologicalClosure_eq
  change futureSpace Q ≤ K
  rw [← hKK]
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.inner_left_of_mem_orthogonal hx
    (projected_zero (hS := hS) (hQ := hQ) (T := T) (u := v) ?_)
  intro k b d hd
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Submodule.inner_left_of_mem_orthogonal (word_mem hS hQ T ?_) hv
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact hd i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total
end
