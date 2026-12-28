module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Stability
public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Local Gibbs resampling upgrades weak convergence to a relative
comparison on every positive bounded test of the finite record,
including any fixed white table. The normalization is unchanged
as the finite free graphs exhaust the lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Window.Ramp (Label sites)
open Window.Ramp.White (base same Sample noise Tag signal)
open Window.Ramp.Dual (Uses Test values cost)
open scoped Topology
namespace Stability
variable {A : Finset Label} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {u : Test Sample} (X : ℝ)

def visible (A : Finset Label) (u : Test Sample) (η : Pattern 2 (sites A)) : ℝ :=
  ∫ Z, u.f (Ramp.White.record X (fillRegion (sites A) XY.aligned η,Z)) ∂noise

theorem visible_meas (A : Finset Label) (u : Test Sample) : Measurable (visible X A u) := by
  have hm := (continuous_fill (sites A) XY.aligned).measurable
  have hc := u.meas.comp ((Ramp.White.measurable_record X).comp (hm.prodMap
    (measurable_id (α := Tag → Ramp.Channel.Vector))))
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

theorem visible_bound (A : Finset Label) (u : Test Sample) (η) :
    ‖visible X A u η‖ ≤ u.K := by
  refine (norm_integral_le_of_norm_le_const (μ := noise)
    (f := fun Z => u.f (Ramp.White.record X (fillRegion (sites A) XY.aligned η,Z)))
    (C := u.K) (ae_of_all _ fun _ => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs]
  exact u.bound _

theorem visible_eq (hu : Uses same A u.f) (σ : SpinConfiguration 2)
    (Z : Tag → Ramp.Channel.Vector) :
    u.f (Ramp.White.record X (σ,Z)) =
      u.f (Ramp.White.record X (fillRegion (sites A) XY.aligned (fun i => σ i.val),Z)) := by
  let τ := fillRegion (sites A) XY.aligned (fun i => σ i.val)
  have hs (i) (hi : i ∈ sites A) : σ i = τ i := by simp [τ,fillRegion,hi]
  apply hu
  intro k hk
  have hm := mem_image_of_mem (Sum.elim (id : Site → Site) (Prod.fst : Tag → Site)) hk
  cases k with
  | inl i => exact hs i hm
  | inr j =>
    change signal X j σ + Z j = signal X j τ + Z j
    simp only [signal, Ramp.Channel.signal, hs j.1 hm]

theorem window_integral (hu : Uses same A u.f) (hν : ResamplesWindow β (sites A) ν) :
    (∫ p, u.f p ∂Ramp.White.law ν X) =
      ∫ η, visible X A u η * windowDensity 2 (sites A) (β,ν) η ∂reference 2 (sites A) := by
  have hm := Ramp.White.measurable_record X
  have hi := (integrable_map_measure u.meas.aestronglyMeasurable hm.aemeasurable).mp
    (u.integrable (Ramp.White.law ν X))
  simp only [Function.comp_def] at hi
  rw [Ramp.White.law,integral_map hm.aemeasurable u.meas.aestronglyMeasurable,integral_prod _ hi,
    ← integral_window hν (visible_meas X A u)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  exact integral_congr_ae (ae_of_all _ (visible_eq X hu σ))

theorem near_of_density {μ : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ}
    (hμ : ResamplesWindow β (sites A) μ) (hν : ResamplesWindow β (sites A) ν)
    (h : ∀ η, (1-δ) * windowDensity 2 (sites A) (β,ν) η ≤ windowDensity 2 (sites A) (β,μ) η ∧
      windowDensity 2 (sites A) (β,μ) η ≤ (1+δ) * windowDensity 2 (sites A) (β,ν) η) :
    Near A (Ramp.White.law μ X) (Ramp.White.law ν X) δ := by
  intro u hu hp
  have hi (D : C(Pattern 2 (sites A),ℝ)) :
      Integrable (fun η => visible X A u η * D η) (reference 2 (sites A)) :=
    (D.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
      (visible_meas X A u).aestronglyMeasurable (Eventually.of_forall (visible_bound X A u))
  have hs (η) : 0 ≤ visible X A u η := integral_nonneg fun _ => hp _
  rw [window_integral X hu hμ,window_integral X hu hν,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono ((hi _).const_mul _) (hi _) fun η => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h η).1 (hs η)
  refine integral_mono (hi _) ((hi _).const_mul _) fun η => ?_
  rw [mul_left_comm (1+δ)]
  exact mul_le_mul_of_nonneg_left (h η).2 (hs η)

theorem window_limit {ι : Type} {l : Filter ι} {μ : ι → ProbabilityMeasure (SpinConfiguration 2)}
    (ht : Tendsto μ l (𝓝 ν)) (hμ : ∀ᶠ i in l, ResamplesWindow β (sites A) (μ i))
    (hν : ResamplesWindow β (sites A) ν)
    (hb : BddAbove (values same base (Ramp.White.law ν X) A)) :
    Tendsto (fun i => cost same base (Ramp.White.law (μ i) X) A) l (𝓝 (cost same base (Ramp.White.law ν X) A)) := by
  refine cost_limit hb fun δ hδ => ?_
  let D := windowDensity 2 (sites A)
  have hn : (Set.univ : Set (Pattern 2 (sites A))).Nonempty :=
    ⟨fun i => XY.aligned i.val,Set.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn hn (D (β,ν)).continuous.continuousOn
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp
    ((D.continuous.tendsto (β,ν)).comp (tendsto_const_nhds.prodMk_nhds ht))
  have hp : 0 < δ * D (β,ν) x := mul_pos hδ (windowDensity_pos β ν x)
  filter_upwards [hμ,hd.eventually (gt_mem_nhds hp)] with i hi he
  apply near_of_density X hi hν
  intro η
  have hu := ((D (β,μ i) - D (β,ν)).norm_coe_le_norm η).trans he.le
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at hu
  have hl := mul_le_mul_of_nonneg_left (hx (Set.mem_univ η)) hδ.le
  change (1-δ) * D (β,ν) η ≤ D (β,μ i) η ∧ D (β,μ i) η ≤ (1+δ) * D (β,ν) η
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hl]

theorem free_cost (hβ : 0 ≤ β) (hb : BddAbove (values same base (Ramp.White.law (XY.freeState β) X) A)) :
    Tendsto (fun Λ : Finset Site => cost same base (Ramp.White.law (XY.freeLaw β Λ) X) A)
      atTop (𝓝 (cost same base (Ramp.White.law (XY.freeState β) X) A)) := by
  refine window_limit X (XY.tendsto_freeLaw hβ (Ω := id) (fun _ => eventually_ge_atTop _))
    ?_ (resamplesWindow_of_gibbs (XY.freeState_gibbs β) _) hb
  filter_upwards [eventually_ge_atTop (neighborhood (sites A))] with Λ hΛ F
  exact integral_resample_of_interior β hΛ 0 XY.aligned (observe F)

end Stability

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
