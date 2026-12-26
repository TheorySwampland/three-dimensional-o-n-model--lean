module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Ward
import Mathlib.Topology.Order.IntermediateValue

/-! Choosing a prescribed transverse susceptibility as in slice (2).
Continuous dependence on positive field strength follows from uniqueness.
When the spontaneous magnetization is zero, every fixed box converges to the
zero-field box as the field is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory PhaseDiagram
open Stiffness.Slab (fieldKernel)
open ExternalField (selectedState selectedState_spec)
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem state_continuous (hN : 2 ≤ N.val) (hβ : 0 < β) (e : Spin N) :
    ContinuousOn (selectedState N β e) (Set.Ioi 0) := by
  intro h hh
  refine tendsto_nhds_of_unique_mapClusterPt fun μ hμ => ?_
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hs : ∀ᶠ t in (U : Filter ℝ), ExternalField.IsSelected β e t (selectedState N β e t) := by
    filter_upwards [hU self_mem_nhdsWithin] with t ht
    exact selectedState_spec hN hβ e ht
  have ht : IsTranslationInvariant μ :=
    (isClosed_translationInvariant N).mem_of_tendsto hu (hs.mono fun _ h' => h'.stationary)
  have hl : Tendsto id (U : Filter ℝ) (𝓝 h) := hU.trans nhdsWithin_le_nhds
  exact (selectedState_spec hN hβ e hh).unique μ ht
    (ExternalField.fieldGibbs_of_tendsto (t := fun t => (β, e, t))
      (q := (β, e, h)) (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hl))
      hu (hs.mono fun _ h' => h'.gibbs))

theorem mass_continuous (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) :
    ContinuousOn (fun h => ∑' x, fieldKernel β i j h x) (Set.Ioi 0) := by
  have hc : ContinuousOn
      (fun h => magnetization (selectedState N β (ExternalField.unit i) h) i / h)
      (Set.Ioi 0) :=
    (((EuclideanSpace.proj i).continuous.comp (continuous_magnetization N)).comp_continuousOn
      (state_continuous hN hβ (ExternalField.unit i))).div continuousOn_id
      (fun _ hh => ne_of_gt hh)
  refine hc.congr fun h hh => ?_
  exact (eq_div_iff (ne_of_gt hh)).mpr
    ((mul_comm _ h).trans (ward hN hij hβ hh).symm)

theorem removal (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (e : Spin N) :
    Tendsto (selectedState N β e) (𝓝[>] 0) (𝓝 (isotropicState N β)) := by
  have hs := ExternalField.selectsPhases hN
  have he := (hs.zero β hβ e _).mpr rfl
  have heq := stationary_eq_isotropic_of_zero hβ hz he.1 he.2.1
  rw [← heq]
  refine (hs.removal β hβ e).tendsto.comp (f := fun t : ℝ => (β, e, t)) ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (show 0 < t from ht).le

theorem zero_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (x : Site) :
    Tendsto (fun h => fieldKernel β i j h x) (𝓝[>] 0)
      (𝓝 (spinTwoPoint (isotropicState N β) x / N)) := by
  obtain ⟨ht, _, ho⟩ := isotropicState_spec N β
  have he := (spinSymmetric_of_isotropic ho).coordinate_pair ht j 0 x
  rw [sub_zero] at he
  rw [← he]
  exact ((continuous_pair j x).tendsto _).comp (removal hN hβ hz (ExternalField.unit i))

theorem mass_diverges (hN : 2 ≤ N.val) (hij : i ≠ j) (hd : β ∈ divergenceSet N)
    (hz : spontaneousMagnetization N β = 0) :
    Tendsto (fun h => ∑' x, fieldKernel β i j h x) (𝓝[>] 0) atTop := by
  have hu := Common.boundary hN hd hz
  refine tendsto_atTop.mpr fun R => ?_
  have hex : ∃ S : Finset Site, R < ∑ x ∈ S, spinTwoPoint (isotropicState N β) x / N := by
    by_contra! hb
    refine hu.divergent (summable_of_sum_le (c := R * N)
      (fun x => (hu.point x).1) (fun S => ?_))
    rw [← div_le_iff₀ (by positivity : 0 < (N : ℝ)), Finset.sum_div]
    exact hb S
  obtain ⟨S, hS⟩ := hex
  have hl := tendsto_finsetSum S fun x _ => zero_limit (i := i) (j := j) hN hd.1 hz x
  filter_upwards [self_mem_nhdsWithin, hl.eventually (lt_mem_nhds hS)] with h hh hs
  exact hs.le.trans ((summable hN hij hd.1 hh).sum_le_tsum S fun x _ => nonneg hN hij hd.1 hh x)

theorem mass_attains (hN : 2 ≤ N.val) (hij : i ≠ j) (hd : β ∈ divergenceSet N)
    (hz : spontaneousMagnetization N β = 0) {s : ℝ} (hs : 0 < s) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / s ∧ ∑' x, fieldKernel β i j h x = s := by
  have hm := mass_diverges hN hij hd hz
  have hv : 0 < 1 / s := by positivity
  have hv' : ∑' x, fieldKernel β i j (1 / s) x ≤ s := by
    simpa using mass_le hN hij hd.1 hv
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 / s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with a h0 h1
    exact ⟨h0, (show a < 1 / s from h1).le⟩
  obtain ⟨a, ha, ha0, ha1⟩ := ((hm.eventually (eventually_ge_atTop s)).and hsmall).exists
  obtain ⟨h, hm', he⟩ := intermediate_value_Icc' ha1
    ((mass_continuous hN hij hd.1).mono (show Set.Icc a (1 / s) ⊆ Set.Ioi 0 from
      fun _ ht => ha0.trans_le ht.1)) (show s ∈ Set.Icc _ _ from ⟨hv', ha⟩)
  exact ⟨h, ha0.trans_le hm'.1, hm'.2, he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
