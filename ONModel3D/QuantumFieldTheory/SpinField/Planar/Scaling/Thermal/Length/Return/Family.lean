module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Determine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Coordinate
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! All free tails of the concatenated sequence select actual field
limits. Fixed magnetic observations pass continuously to tails. A
countable set of extra measurable readings may be selected jointly
with the convergence of the laws in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter MeasureTheory Critical
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle)
open scoped Topology

variable {D : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}

/-- The mass times the physical radius goes to zero in the same
sequence that realizes the law and all of its moments. -/
def Origin (D : ℝ) (P : FieldLaw 2) : Prop :=
  ∃ (b : ℕ → Band) (u : ℕ → ℕ), Tendsto u atTop atTop ∧
    (∀ i, (2 : ℝ)^(u i) * m (b i) ≤ D) ∧
    Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0) ∧
    HasFieldLimit atTop (fun i => row (b i) (u i)) P

theorem Origin.inWindow {P : FieldLaw 2} (h : Origin D P) : InWindow D P := by
  obtain ⟨b,u,hu,hw,_,hl⟩ := h
  exact ⟨b,u,hu,hw,hl⟩

def Schedule.field (s : Schedule D) (k : ℕ) := row (s.b k) (s.u k)

structure Family (s : Schedule D) (F : Tail → FieldLaw 2) : Prop where
  limit : ∀ U, HasFieldLimit (U.val : Filter ℕ) s.field (F U)
  origin : ∀ U, Origin D (F U)

theorem family (s : Schedule D) : ∃ F, Family s F := by
  have hi (k : ℕ) : Collision.HasProducts (s.field k) := by
    intro n f
    exact (isLatticeField _).integrable _ _ (OrderedPhase.continuous_product f)
  have hu (U : Tail) : ∃ P ∈ {Q | Origin D Q}, HasFieldLimit (U.val : Filter ℕ) s.field P := by
    refine FirstZero.Return.determine hi (fun a ha => ?_) U
    obtain ⟨k,P,hk,hl⟩ := extract (s.b ∘ a) (s.u ∘ a)
    have ht := ha.comp hk.tendsto_atTop
    exact ⟨k,P,hk,⟨s.b ∘ a ∘ k, s.u ∘ a ∘ k, s.grows.comp ht,
      fun i => s.window _, s.vanishing.comp ht, hl⟩,hl⟩
  choose F hF hlim using hu
  exact ⟨F,hlim,hF⟩

private theorem continuous_real {a : ℕ → ℝ} {X : Tail → ℝ}
    (h : ∀ U : Tail, Tendsto a (U.val : Filter ℕ) (𝓝 (X U))) : Continuous X := by
  refine continuous_iff_continuousAt.mpr fun U => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let E := {j | dist (a j) (X U) < ε/2}
  have hs : E ∈ U.val := Metric.tendsto_nhds.mp (h U) _ (half_pos hε)
  have ho : IsOpen {V : Tail | E ∈ V.val} :=
    (ultrafilter_isOpen_basic E).preimage continuous_subtypeVal
  filter_upwards [ho.mem_nhds hs] with V hv
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((h V).dist (tendsto_const_nhds (x := X U)))
  exact (show ∀ᶠ j in (V.val : Filter ℕ), dist (a j) (X U) < ε/2 from hv).mono fun _ hj => hj.le

theorem Family.continuous (h : Family s F) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun U =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have hc : Continuous (fun V => ∫ ω, f ω ∂(F V).toMeasure) :=
    continuous_real (a := fun k => ∫ ω, f ω ∂(s.field k).toMeasure)
      (fun V => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h.limit V).1 f)
  exact hc.tendsto U

theorem Family.moments (h : Family s F) (n : ℕ) (f : Fin n → SpinTest 2) :
    Continuous (fun V => mixedMoment (F V) f) :=
  continuous_real (a := fun k => mixedMoment (s.field k) f) (fun U => ((h.limit U).2 n f).2.2)

theorem Family.tendsto {ι : Type} {l : Filter ι} {v : ι → Tail} {U : Tail}
    (h : Family s F) (ht : Tendsto v l (𝓝 U)) : HasFieldLimit l (F ∘ v) (F U) :=
  ⟨(h.continuous.tendsto U).comp ht, fun n f => ⟨((h.limit U).2 n f).1,
    fun i => ((h.limit (v i)).2 n f).1, ((h.moments n f).tendsto U).comp ht⟩⟩

open IntegerCharge.Growth.Return (Visits Carries Reads)

theorem Family.recurrent (h : Family s F) {ι : Type} [Countable ι] (f : ι → Tail → ℝ)
    (hf : ∀ k, @Measurable Tail ℝ (borel Tail) _ (f k)) :
    ∃ q : Cycle, Visits middle q ∧ Carries F q ∧ ∀ k, Reads q (f k) := by
  have hp := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  obtain ⟨B,hB,hs⟩ := IntegerCharge.Growth.Sample.distances
    (a := fun n => (s.field n).map OrderedPhase.fieldCoordinates)
    (G := fun U => (F U).map OrderedPhase.fieldCoordinates)
    (fun U => (hp.tendsto _).comp (h.limit U).1)
  have hsep (U V : Tail) (he : ∀ k, B k U = B k V) : F U = F V :=
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure (hs U V he))
  let g : ℕ ⊕ ι → Tail → ℝ := Sum.elim B f
  have hg : ∀ k, @Measurable Tail ℝ (borel Tail) _ (g k) := by
    rintro (k | k)
    · exact (hB k).borel_measurable
    · exact hf k
  obtain ⟨q,hq,hr⟩ := IntegerCharge.Growth.Return.selection middle_dense g hg
  have hu (k) : Reads q (B k) := hr (.inl k)
  exact ⟨q,hq,⟨IntegerCharge.Growth.Return.repeats hB hsep (fun k => (hu k).inward),
    IntegerCharge.Growth.Return.repeats hB hsep (fun k => (hu k).outward)⟩,
    fun k => hr (.inr k)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
