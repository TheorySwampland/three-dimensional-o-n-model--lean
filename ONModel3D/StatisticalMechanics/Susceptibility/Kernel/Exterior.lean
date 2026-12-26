module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-! Mixing of the selected state for continuous cylinder readings. A bounded
tilt supported far away preserves each fixed local Gibbs equation eventually.
The two opposite tilts have the original state as their midpoint, so their
limits are dominated by the selected state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory PhaseDiagram
open ExternalField (IsFieldGibbs IsSelected fieldResample fieldResample_eq
  isFieldGibbs_iff continuous_fieldResample)
open scoped Topology NNReal

variable {N : ℕ+} {e : Spin N} {β h : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exterior_product {Λ : Finset Site} {G : C(SpinConfiguration N, ℝ)}
    (hG : ∀ σ η, G (fillRegion Λ σ η) = G σ) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    fieldResample β e h Λ (F * G) σ = fieldResample β e h Λ F σ * G σ := by
  rw [fieldResample_eq, fieldResample_eq, mul_right_comm F,
    ExternalField.resample_mul_exterior β Λ _ G hG, div_mul_eq_mul_div]

theorem gibbs_of_tilt_limit {ι : Type*} {l : Filter ι} [l.NeBot] (hg : IsFieldGibbs β e h ν)
    {G : ι → C(SpinConfiguration N, ℝ)}
    (he : ∀ Λ : Finset Site, ∀ᶠ i in l, ∀ σ η, G i (fillRegion Λ σ η) = G i σ)
    {t : ℝ} {ht : ∀ i, |t| * (2 * ‖G i‖) ≤ 1}
    {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hu : Tendsto (fun i => tiltLaw ν (G i) t (ht i)) l (𝓝 μ)) : IsFieldGibbs β e h μ := by
  refine isFieldGibbs_iff.mpr fun Λ F => ?_
  let H : C(SpinConfiguration N, ℝ) := ⟨_, continuous_fieldResample β e h Λ F⟩
  refine tendsto_nhds_unique (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto
    _).comp hu) ((((ProbabilityMeasure.continuous_integral_continuousMap H).tendsto _).comp
      hu).congr' ?_)
  filter_upwards [he Λ] with i hi
  let W := tiltWeight ν (G i) t
  have hw (σ η) : W (fillRegion Λ σ η) = W σ := by
    change 1 + t * (G i (fillRegion Λ σ η) - readings ν (G i)) = 1 + t * (G i σ - readings ν (G i))
    rw [hi]
  have ha := isFieldGibbs_iff.mp hg Λ (F * W)
  simp only [ContinuousMap.mul_apply, exterior_product hw] at ha
  simp only [Function.comp_apply, integral_tiltLaw]
  exact ha.symm

theorem selected_of_midpoint (hs : IsSelected β e h ν)
    {μ ρ : ProbabilityMeasure (SpinConfiguration N)} (hμ : IsFieldGibbs β e h μ)
    (he : midpointLaw μ ρ = ν) : μ = ν := by
  let t := (1/2 : ℝ).toNNReal
  have ht : t ≠ 0 := by norm_num [t]
  refine hs.dominated μ hμ t⁻¹ ?_
  rw [← he]
  change μ.toMeasure ≤ t⁻¹ • (t • μ.toMeasure + t • ρ.toMeasure)
  rw [smul_add, inv_smul_smul₀ ht]
  exact Measure.le_add_right le_rfl

theorem tendsto_tilt {ι : Type*} {l : Filter ι} (hs : IsSelected β e h ν)
    {G : ι → C(SpinConfiguration N, ℝ)}
    (he : ∀ Λ : Finset Site, ∀ᶠ i in l, ∀ σ η, G i (fillRegion Λ σ η) = G i σ)
    {t : ℝ} (ht : ∀ i, |t| * (2 * ‖G i‖) ≤ 1) :
    Tendsto (fun i => tiltLaw ν (G i) t (ht i)) l (𝓝 ν) := by
  have hn (i) : |(-t)| * (2 * ‖G i‖) ≤ 1 := by simpa only [abs_neg] using ht i
  refine tendsto_nhds_of_unique_mapClusterPt fun μ hμ => ?_
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  let v (i : ι) := tiltLaw ν (G i) (-t) (hn i)
  have hv : Tendsto v U (𝓝 (U.map v).lim) := (U.map v).le_nhds_lim
  have hg := gibbs_of_tilt_limit hs.gibbs (G := G) (ht := ht)
    (fun Λ => (he Λ).filter_mono hU) hu
  refine selected_of_midpoint (ρ := (U.map v).lim) hs hg ?_
  exact tendsto_nhds_unique (((continuous_midpointLaw N).tendsto _).comp (hu.prodMk_nhds hv))
    (tendsto_const_nhds.congr fun i => (opposite_tilts ν (G i) (ht i) (hn i)).symm)

theorem tendsto_lag (hs : IsSelected β e h ν) {T : Finset Site}
    (F : C(SpinConfiguration N, ℝ)) (G : C(Pattern N T, ℝ)) :
    Tendsto (lagCovariance ν F (observe G)) cofinite (𝓝 0) := by
  let H (a : Site) : C(SpinConfiguration N, ℝ) := (observe G).comp ⟨_, continuous_shift a⟩
  let t := (2 * ‖G‖ + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb (a) : |t| * (2 * ‖H a‖) ≤ 1 := by
    have h1 : ‖H a‖ ≤ ‖G‖ :=
      ((H a).norm_le (norm_nonneg _)).mpr (fun _ => G.norm_coe_le_norm _)
    rw [abs_of_pos ht]
    refine (inv_mul_le_iff₀ (by positivity : 0 < 2 * ‖G‖ + 1)).mpr ?_
    linarith only [h1]
  have he (Λ : Finset Site) : ∀ᶠ a in cofinite, ∀ σ η, H a (fillRegion Λ σ η) = H a σ := by
    filter_upwards [eventually_move_disjoint T Λ] with a ha σ η
    refine congrArg G (funext fun i => ?_)
    have hi : a + i.val ∈ move a T := Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩
    change fillRegion Λ σ η (a + i.val) = σ (a + i.val)
    rw [fillRegion, dite_eq_right (Finset.disjoint_left.mp ha hi)]
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp
    (tendsto_tilt hs he hb)
  change Tendsto (fun a => readings (tiltLaw ν (H a) t (hb a)) F) cofinite (𝓝 (readings ν F)) at hl
  have h1 := (hl.sub_const (readings ν F)).div_const t
  rw [sub_self, zero_div] at h1
  refine h1.congr fun a => ?_
  rw [readings_tiltLaw, add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
