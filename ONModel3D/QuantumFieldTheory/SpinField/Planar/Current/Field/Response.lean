module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Mass
public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Steps

/-! The selected homogeneous-field state at the planar susceptibility
threshold. The two field monotonicities come from distinct finite-volume
inequalities, passed to the same thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold
open StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (project)
open Stiffness.Slab (fieldKernel)
open scoped Topology

variable {h k : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The physical field is coupled directly to the zeroth spin coordinate. -/
def magnet (h : ℝ) : ℝ :=
  magnetization (ExternalField.selectedState 2 betaChi (ExternalField.unit 0) h) 0

/-- The second harmonic in the selected state, using cos(2θ) = 1 - 2 sin²θ. -/
def harmonic (h : ℝ) : ℝ := 1 - 2 * fieldKernel (N := 2) betaChi 0 1 h 0

theorem ward (hh : 0 < h) : magnet h = h * Moment.mass h :=
  Kernel.ward (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh

theorem mass_pos (hh : 0 < h) : 0 < Moment.mass h :=
  Kernel.mass_pos (by decide) (by decide) betaChi_pos hh

theorem magnet_pos (hh : 0 < h) : 0 < magnet h := by
  rw [ward hh]
  exact mul_pos hh (mass_pos hh)

theorem magnet_le_one (hh : 0 < h) : magnet h ≤ 1 := by
  rw [ward hh, ← le_div_iff₀' hh]
  exact Kernel.mass_le (by decide) (by decide) betaChi_pos hh

theorem magnet_mono (hh : 0 < h) (hk : h ≤ k) : magnet h ≤ magnet k :=
  le_of_tendsto_of_tendsto'
    (Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0)
    (Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos (hh.trans_le hk) 0)
    (fun L => FixedCenter.Large.Response.level_mono (project L) betaChi 0 hk)

theorem kernel_anti (hh : 0 < h) (hk : h ≤ k) (x : Site) :
    fieldKernel (N := 2) betaChi 0 1 k x ≤ fieldKernel (N := 2) betaChi 0 1 h x := by
  refine le_of_tendsto_of_tendsto'
    (Kernel.tendsto_torus (by decide) betaChi_pos (hh.trans_le hk) x)
    (Kernel.tendsto_torus (by decide) betaChi_pos hh x) fun L => ?_
  exact Stiffness.Slab.kernel_anti (u := Prod.fst) (v := FixedCenter.Large.target (project L))
    (by decide) (by decide) (by decide) (fun _ => betaChi_pos.le)
    (fun _ => hh.le) (fun _ => hk) _ _

theorem mass_anti (hh : 0 < h) (hk : h ≤ k) : Moment.mass k ≤ Moment.mass h :=
  Summable.tsum_le_tsum (kernel_anti hh hk)
    (Kernel.summable (by decide) (by decide) betaChi_pos (hh.trans_le hk))
    (Kernel.summable (by decide) (by decide) betaChi_pos hh)

theorem magnet_ratio_anti (hh : 0 < h) (hk : h ≤ k) :
    magnet k / k ≤ magnet h / h := by
  have hk' := hh.trans_le hk
  rw [ward hk', ward hh, mul_div_cancel_left₀ _ hk'.ne', mul_div_cancel_left₀ _ hh.ne']
  exact mass_anti hh hk

theorem kernel_le_free (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x : Site) :
    fieldKernel (N := 2) betaChi 0 1 h x ≤ twoPoint ν x / 2 := by
  have hb := state_of_free hν
  have he := PhaseDiagram.stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  rw [he]
  exact Kernel.le_zero (N := 2) (by decide) (by decide) (by decide) betaChi_pos hh x

theorem harmonic_mono (hh : 0 < h) (hk : h ≤ k) : harmonic h ≤ harmonic k :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (kernel_anti hh hk 0) (by norm_num)) _

theorem harmonic_le (hh : 0 < h) : harmonic h ≤ magnet h ^ 2 := by
  rw [ward hh, harmonic, sub_le_iff_le_add']
  exact Kernel.diagonal (N := 2) (by decide) (by decide) betaChi_pos hh

theorem magnet_continuous : ContinuousOn magnet (Set.Ioi 0) :=
  ((EuclideanSpace.proj (0 : Fin (2 : ℕ+))).continuous.comp
    (PhaseDiagram.continuous_magnetization 2)).comp_continuousOn
    (Kernel.state_continuous (by decide) betaChi_pos (ExternalField.unit 0))

theorem magnet_zero : Tendsto magnet (𝓝[>] 0) (𝓝 0) := by
  have hb := state_at_chi
  have he := PhaseDiagram.stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  have hz := PhaseDiagram.magnetization_free free_at_chi
  rw [he] at hz
  have ht := ((EuclideanSpace.proj (0 : Fin (2 : ℕ+))).continuous.tendsto _).comp
    (((PhaseDiagram.continuous_magnetization 2).tendsto _).comp
      (Kernel.removal (by decide) betaChi_pos hb.zero (ExternalField.unit 0)))
  rw [hz] at ht
  exact ht

/-- Cut the field interval by a prescribed relative drop of the magnetization.
No lower bound on the ratio of the two fields is required. -/
theorem attain_fraction (hh : 0 < h) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ k : ℝ, 0 < k ∧ k < h ∧ magnet k = δ * magnet h := by
  have hm := magnet_pos hh
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < h ∧ magnet a < δ * magnet h := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh),
      magnet_zero.eventually_lt_const (mul_pos hδ hm)] with a ha hah ha'
    exact ⟨ha, hah, ha'⟩
  obtain ⟨a, ha, hah, ha'⟩ := hs.exists
  have hlt := mul_lt_of_lt_one_left hm hδ'
  obtain ⟨k, hk, he⟩ := intermediate_value_Icc (show a ≤ h from le_of_lt hah)
    (magnet_continuous.mono (show Set.Icc a h ⊆ Set.Ioi 0 from fun _ hx =>
      lt_of_lt_of_le ha hx.1)) (show δ * magnet h ∈ Set.Icc _ _ from ⟨ha'.le, hlt.le⟩)
  exact ⟨k, lt_of_lt_of_le ha hk.1, hk.2.lt_of_ne (fun hkh => hlt.ne (he.symm.trans
    (congrArg magnet hkh))), he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
