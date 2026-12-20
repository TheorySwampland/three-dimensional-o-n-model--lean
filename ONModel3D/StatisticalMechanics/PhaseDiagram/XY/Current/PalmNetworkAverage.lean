module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkMove
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Express the Palm averages as readings on the original unrecentered
network. The simultaneous statement over all copies is a measurable event,
so that a full-measure assertion can later be passed through a local change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped ENNReal Topology

def addressReading (ω : Network) (p : Address) : ℝ := reading (copyAt ω p)

theorem rootReading_recenter (ω : Network) (p : Address) :
    rootReading (recenter ω p) = addressReading ω p := by
  rw [recenter,rootReading,copyAt_shift,Prod.mk.eta]
  rfl

theorem measurable_recenter (p : Address) : Measurable (fun ω => recenter ω p) :=
  (measurable_shiftNetwork p.1).prodMk measurable_const

theorem average_recenter (ω : Network) {f : Address → Address} {δ : Network × Index → Address}
    (hc : Function.Semiconj (recenter ω) f (Palm.reroot shiftNetwork δ)) (n : ℕ) (p : Address) :
    birkhoffAverage ℝ (Palm.reroot shiftNetwork δ) rootReading n (recenter ω p) =
      birkhoffAverage ℝ f (addressReading ω) n p := by
  unfold birkhoffAverage birkhoffSum
  refine congrArg (fun z : ℝ => (n : ℝ)⁻¹ • z) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hc.iterate_right i p,rootReading_recenter]

theorem measurable_average_next (p : Address) (n : ℕ) :
    Measurable (fun ω => birkhoffAverage ℝ (successor ω) (addressReading ω) n p) := by
  simp_rw [← average_recenter _ (recenter_next _) n p]
  exact (measurable_birkhoffAverage (Palm.measurable_reroot measurable_shiftNetwork
    measurable_nextStep) measurable_rootReading).comp (measurable_recenter p)

theorem measurable_average_prev (p : Address) (n : ℕ) :
    Measurable (fun ω => birkhoffAverage ℝ (predecessor ω) (addressReading ω) n p) := by
  simp_rw [← average_recenter _ (recenter_prev _) n p]
  exact (measurable_birkhoffAverage (Palm.measurable_reroot measurable_shiftNetwork
    measurable_prevStep) measurable_rootReading).comp (measurable_recenter p)

/-- Both directions include the given copy as their term of index zero. -/
def HasOrbitAverage (ω : Network) (p : Address) (r : ℝ) : Prop :=
  Tendsto (birkhoffAverage ℝ (successor ω) (addressReading ω) · p) atTop (𝓝 r) ∧
  Tendsto (birkhoffAverage ℝ (predecessor ω) (addressReading ω) · p) atTop (𝓝 r)

def AllOrbitAverages (ω : Network) : Prop :=
  ∀ p, IsAt ω false p → ∃ r, HasOrbitAverage ω p r

theorem HasOrbitAverage.unique {ω : Network} {p : Address} {r s : ℝ}
    (hr : HasOrbitAverage ω p r) (hs : HasOrbitAverage ω p s) : r = s :=
  tendsto_nhds_unique hr.1 hs.1

theorem measurableSet_exists_orbitAverage (p : Address) :
    MeasurableSet {ω | ∃ r, HasOrbitAverage ω p r} := by
  let a (n : ℕ) (ω : Network) := birkhoffAverage ℝ (successor ω) (addressReading ω) n p
  let b (n : ℕ) (ω : Network) := birkhoffAverage ℝ (predecessor ω) (addressReading ω) n p
  have he : {ω | ∃ r, HasOrbitAverage ω p r} =
      {ω | ∃ r, Tendsto (fun n => a n ω) atTop (𝓝 r)} ∩
      {ω | Tendsto (fun n => b n ω - a n ω) atTop (𝓝 0)} := by
    ext ω
    constructor
    · rintro ⟨r,hf,hp⟩
      refine ⟨⟨r,hf⟩,?_⟩
      change Tendsto (fun n => b n ω - a n ω) atTop (𝓝 0)
      simpa only [sub_self,a,b] using hp.sub hf
    · rintro ⟨⟨r,hf⟩,hd⟩
      refine ⟨r,hf,?_⟩
      simpa only [sub_add_cancel,zero_add] using hd.add hf
  rw [he]
  exact (measurableSet_exists_tendsto (measurable_average_next p)).inter
    (measurableSet_tendsto (𝓝 (0 : ℝ)) fun n =>
      (measurable_average_prev p n).sub (measurable_average_next p n))

theorem measurableSet_allOrbitAverages : MeasurableSet {ω | AllOrbitAverages ω} := by
  simp only [AllOrbitAverages,Set.ofPred_forall]
  exact MeasurableSet.iInter fun p =>
    (measurableSet_isAt false p).imp (measurableSet_exists_orbitAverage p)

/-- Apply to either the original or the transformed stationary law. -/
theorem ae_allOrbitAverages {μ : Measure Network}
    (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hv : ∀ᵐ ω ∂μ, Valid ω) (hfin : (∑' i, μ (outgoing i)) < ∞) :
    ∀ᵐ ω ∂μ, AllOrbitAverages ω := by
  have h := Palm.ae_tendsto_all_roots hτ shiftNetwork_zero shiftNetwork_neg
    measurableSet_outgoing measurable_nextStep measurable_prevStep
    (hv.mono fun _ h => next_bijOn h) (Eventually.of_forall next_leftInvOn)
    hfin (integrable_rootReading hfin)
  filter_upwards [h] with ω hω p hp
  obtain ⟨r,hr,hr'⟩ := hω p.1 p.2 ((mem_addresses_iff ω p).mpr hp)
  refine ⟨r,hr.congr' ?_,hr'.congr' ?_⟩
  · exact Eventually.of_forall fun n => average_recenter ω (recenter_next ω) n p
  · exact Eventually.of_forall fun n => average_recenter ω (recenter_prev ω) n p

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
