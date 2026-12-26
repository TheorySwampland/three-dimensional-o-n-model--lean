module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Truncation

/-! Joint integrability on a segment. The raised set may vary measurably
with the ordered pair of endpoints. For each of its finitely many values
the integrands are continuous on a compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Transport (point speed Smooth)
open Coordinate (clip)
open Moderate.Exchange (tableGain continuous_tableGain)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d : V → ℝ} {c : ℝ → ℝ}
local notation "P" => ((V → ℝ) × (V → ℝ))

omit [DecidableEq V] in
theorem integrable_choice {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : Set X} (hT : IsCompact T)
    (ht : ∀ᵐ x ∂μ, x ∈ T) {B : X → Finset V} (hB : Measurable B)
    {f : Finset V → X → ℝ} (hf : ∀ s, Continuous (f s)) :
    Integrable (fun x => f (B x) x) μ := by
  have hm : Measurable (fun z : X × Finset V => f z.2 z.1) :=
    measurable_from_prod_countable_left fun s => (hf s).measurable
  have hc : Continuous (fun x => ∑ s : Finset V, |f s x|) :=
    continuous_finsetSum _ fun s _ => (hf s).abs
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound (hm.comp (measurable_id.prodMk hB)).aestronglyMeasurable C ?_
  filter_upwards [ht] with x hx
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun s => |f s x|) (fun _ _ => abs_nonneg _)
    (mem_univ (B x))).trans ((le_abs_self _).trans (hC x hx))

variable {π : Measure ((V → ℝ) × (V → ℝ))} [IsFiniteMeasure π]

omit [Fintype V] [DecidableEq V] [IsFiniteMeasure π] in
theorem path_mem (hz : ∀ᵐ z ∂π, z ∈ (Set.Icc 0 d ×ˢ Set.Icc 0 d)) (a b : ℝ) :
    ∀ᵐ p ∂π.prod (volume.restrict (Set.Icc a b)), p ∈ (Set.Icc 0 d ×ˢ Set.Icc 0 d) ×ˢ Set.Icc a b :=
  (Measure.quasiMeasurePreserving_fst.ae hz).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))

omit [Fintype V] [DecidableEq V] in
theorem continuous_point_joint : Continuous fun p : P × ℝ => point p.2 p.1 := by
  unfold point
  fun_prop

theorem integrable_raised_gain (hn : Network u v J D) (t : E → ℝ)
    (hz : ∀ᵐ z ∂π, z ∈ (Set.Icc 0 d ×ˢ Set.Icc 0 d)) (h : ℝ) :
    Integrable (fun z => tableGain u v J t (raised (bad h z) d z.2)) π :=
  integrable_choice (f := fun B z => tableGain u v J t (raised B d z.2))
    (isCompact_Icc.prod isCompact_Icc) hz (measurable_bad _) (fun B =>
      (continuous_tableGain hn.strength _).comp ((continuous_raised B d).comp continuous_snd))

theorem integrable_via_joint (hn : Network u v J D) (t : E → ℝ) (b h : ℝ) (hc : Smooth c)
    (hz : ∀ᵐ z ∂π, z ∈ (Set.Icc 0 d ×ˢ Set.Icc 0 d)) (r s : ℝ) :
    Integrable (Function.uncurry (fun z a => via u v J t b d h c a z))
      (π.prod (volume.restrict (Set.Icc r s))) := by
  let f (B : Finset V) (p : P × ℝ) := ∑ i, G u v J t b d B (point p.2 p.1) i *
    (clip b (d i) (point p.2 p.1 i) * speed c p.1 i)
  refine integrable_choice (f := f) ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    (path_mem hz r s) ((measurable_bad h).comp measurable_fst) (fun B => ?_)
  refine continuous_finsetSum _ fun i _ => ((continuous_G hn t b d B i).comp
    continuous_point_joint).mul ?_
  exact ((Coordinate.continuous_clip b (d i)).comp
    ((continuous_apply i).comp continuous_point_joint)).mul
      ((continuous_apply i).comp (hc.continuous_speed.comp continuous_fst))

theorem integrable_price_joint (hn : Network u v J D) (t : E → ℝ) (L : ℝ)
    (hz : ∀ᵐ z ∂π, z ∈ (Set.Icc 0 d ×ˢ Set.Icc 0 d)) (r s : ℝ) :
    Integrable (Function.uncurry (fun z a => price u v J t d L (point a z)))
      (π.prod (volume.restrict (Set.Icc r s))) := by
  have hc := (continuous_price hn t d L).comp continuous_point_joint
  have hk : IsCompact ((Set.Icc 0 d ×ˢ Set.Icc 0 d) ×ˢ Set.Icc r s) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C ((path_mem hz r s).mono hC)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
