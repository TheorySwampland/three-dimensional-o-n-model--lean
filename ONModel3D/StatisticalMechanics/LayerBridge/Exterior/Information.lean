module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Density
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Envelope
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Subarea

/-! Uniform mutual information for every measurable exterior record,
os/vector/surface.md, lines 98–105, equation (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory LayerBridge.Surface
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

variable {A : Type*} [MeasurableSpace A] {L w : ℕ}

theorem information_le_worst (hμ : InRegion β (box (L+w)) μ)
    {O : SpinConfiguration N → A} (ho : Measurable O)
    (hd : DependsOn O (box (L+w) : Set Site)ᶜ) :
    information (box L) μ O ≤ ENNReal.ofReal (worst N β L w) :=
  information_le (box_mono (Nat.le_add_right L w)) hμ ho hd fun σ =>
    entropy_le_worst (region_kernel β _ σ) hμ

theorem entropy_of_kernels (β : ℝ) (L w : ℕ) (σ τ : SpinConfiguration N) :
    InformationTheory.klDiv
      ((updateLaw β (box (L+w)) σ).toMeasure.map (read (box L)))
      ((updateLaw β (box (L+w)) τ).toMeasure.map (read (box L))) ≤
        ENNReal.ofReal (worst N β L w) := by
  have h := box_mono (Nat.le_add_right L w)
  rw [marginal_klDiv (updates_kernel β h σ).window (updates_kernel β h τ).window]
  exact ENNReal.ofReal_le_ofReal (entropy_le_worst (region_kernel _ _ _) (region_kernel _ _ _))

def maxInformation (N : ℕ+) (β : ℝ) (L w : ℕ) (A : Type*) [MeasurableSpace A] : ℝ≥0∞ :=
  ⨆ μ : ProbabilityMeasure (SpinConfiguration N), ⨆ _ : InRegion β (box (L+w)) μ,
    ⨆ O : SpinConfiguration N → A, ⨆ _ : Measurable O,
      ⨆ _ : DependsOn O (box (L+w) : Set Site)ᶜ, information (box L) μ O

theorem maxInformation_le (N : ℕ+) (β : ℝ) (L w : ℕ) (A : Type*) [MeasurableSpace A] :
    maxInformation N β L w A ≤ ENNReal.ofReal (worst N β L w) :=
  iSup_le fun _ => iSup_le fun hm => iSup_le fun _ => iSup_le fun ho => iSup_le fun hd =>
    information_le_worst hm ho hd

theorem tendsto_information (hs : Subarea N β) {w : ℕ → ℕ} (hw : Tendsto w atTop atTop)
    (Y : ℕ → Type*) [∀ L, MeasurableSpace (Y L)] :
    Tendsto (fun L => maxInformation N β L (w L) (Y L) / (L:ℝ≥0∞)^2) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_worst N β hs hw)
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (maxInformation_le _ _ _ _ _) _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
