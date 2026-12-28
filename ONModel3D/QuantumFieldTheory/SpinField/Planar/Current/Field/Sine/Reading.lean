module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Kernel
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Drop
import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Tilt

/-! Both transverse readings are centered in the selected state. Reflection
positivity therefore compares the mixed row with the two axial values
without introducing a term from the means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory ProbabilityTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt)
open Stiffness.Slab (fieldKernel)
open PhaseDiagram.Decay.Product.Axis (IsReading continuous_component)
open PhaseDiagram.Decay (axis)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {h : ℝ}

def secondSine (z : Spin 2) := 2 * (z.val 0 * z.val 1)

theorem continuous_secondSine : Continuous secondSine :=
  ((continuous_component 0).mul (continuous_component 1)).const_mul 2

theorem periodic_sine_zero (L : Side) (h : ℝ) :
    LeeYang.mean (tilt betaChi (project L) 0 h) (fun σ => secondSine (σ 0)) = 0 := by
  have ht := Mark.mean_reflect (u := Prod.fst) (v := FixedCenter.Large.target (project L))
    (J := fun _ => betaChi) (w := Stiffness.Slab.profile 0 (fun _ => h))
    (k := 1) (Stiffness.Slab.profile_free (by decide)) (fun σ => secondSine (σ 0))
  simp only [secondSine, Mark.reflect_ne (by decide : (0 : Fin (2 : ℕ+)) ≠ 1),
    Mark.reflect_eq, mul_neg, LayerBridge.Capacity.mean_neg] at ht
  rw [Kernel.tilt_eq_act,Stiffness.Slab.act_eq]
  unfold secondSine
  linarith only [ht]

theorem secondSine_zero (hh : 0 < h) (x : Site) :
    (∫ σ, secondSine (σ x) ∂(state h).toMeasure) = 0 := by
  have hs : IsTranslationInvariant (state h) :=
    (ExternalField.selectedState_spec (by decide) betaChi_pos (ExternalField.unit 0) hh).stationary
  have hc : Continuous fun σ : SpinConfiguration 2 => secondSine (σ 0) :=
    continuous_secondSine.comp (continuous_apply _)
  have h₀ := integral_map (μ := (state h).toMeasure) (hs x).aemeasurable hc.aestronglyMeasurable
  rw [(hs x).map_eq] at h₀
  simp only [add_zero] at h₀
  exact h₀.symm.trans (tendsto_nhds_unique (reading_limit hh 0 (fun z _ => secondSine z) hc)
    (tendsto_const_nhds.congr fun L => (periodic_sine_zero L h).symm))

theorem sine_reading (hh : 0 < h) : IsReading (state h) secondSine (sine h) := by
  have hs : IsTranslationInvariant (state h) :=
    (ExternalField.selectedState_spec (by decide) betaChi_pos (ExternalField.unit 0) hh).stationary
  refine ⟨Kernel.reflected (by decide) betaChi_pos hh 0,continuous_secondSine,fun x y => ?_,
    fun x => (sine_bounds hh x).1⟩
  have hc (z : Site) : Continuous fun σ : SpinConfiguration 2 => secondSine (σ z) :=
    continuous_secondSine.comp (continuous_apply _)
  have hL (z : Site) : MemLp (fun σ : SpinConfiguration 2 => secondSine (σ z)) 2
      (state h).toMeasure := (hc z).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [covariance_comm,covariance_eq_sub (hL y) (hL x),secondSine_zero hh,zero_mul,sub_zero]
  have hd : Continuous fun σ : SpinConfiguration 2 =>
      secondSine (σ 0) * secondSine (σ (x-y)) := (hc 0).mul (hc _)
  have ht := integral_map (μ := (state h).toMeasure) (hs y).aemeasurable hd.aestronglyMeasurable
  rw [(hs y).map_eq] at ht
  simp only [add_zero,add_sub_cancel] at ht
  refine ht.symm.trans ?_
  rw [sine, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only [Pi.mul_apply,secondSine,Average.Rotor.X,Average.Rotor.Y]
  ring

theorem mixed_cov (hh : 0 < h) (x : Site) : mixed h x =
    covariance (fun σ : SpinConfiguration 2 => secondSine (σ 0))
      (fun σ => (σ x).val 1) (state h).toMeasure := by
  have hr := Kernel.reading (N := 2) (i := 0) (j := 1) (by decide)
    (by decide) betaChi_pos hh
  rw [covariance_eq_sub ((sine_reading hh).site 0).memLp (hr.site x).memLp,
    secondSine_zero hh,zero_mul,sub_zero,mixed, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only [Pi.mul_apply,secondSine,Average.Rotor.X,Average.Rotor.Y]
  ring


private theorem mirror_pair {φ ψ : Spin 2 → ℝ} {S T : Site → ℝ}
    (hφ : IsReading (state h) φ S) (hψ : IsReading (state h) ψ T)
    (x y : Site) (i : Fin 3) (hi : y i ≤ x i) :
    covariance (fun σ : SpinConfiguration 2 => φ (σ x)) (fun σ => ψ (σ y))
      (state h).toMeasure ^ 2 ≤ S (axis (x i - y i).natAbs) * T (axis (x i - y i).natAbs) := by
  let n := Normal.axis i
  let k := x i + y i
  have hx : k ≤ n.ht x := by rw [Normal.axis_ht]; unfold k; omega
  have hy : Set.MapsTo (n.mirror k) {y} {z | k ≤ n.ht z} := by
    rintro z (rfl : z = y)
    change k ≤ n.ht (n.mirror k z)
    rw [n.ht_mirror,Normal.axis_ht]
    unfold k
    omega
  have hc := (n.mirror_positive hφ.positive k).covariance_sq_le_of_opposite
    (n.mirror_preserving hφ.positive k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton y) hy (hφ.site x) (hψ.site y)
  have he (z : Site) : z - n.mirror k z = (2 * z i - k) • (Normal.axis i).v := by
    rw [Normal.mirror,sub_add_cancel_left,← neg_smul,neg_sub,Normal.axis_ht]
  change _ ≤ covariance (fun σ => φ (σ x)) (fun σ => φ (σ (n.mirror k x))) (state h).toMeasure *
    covariance (fun σ => ψ (σ y)) (fun σ => ψ (σ (n.mirror k y))) (state h).toMeasure at hc
  rwa [hφ.pair,hψ.pair,he,he,hφ.smul_axis,hψ.smul_axis,
    show 2 * x i - k = x i - y i by unfold k; ring,
    show 2 * y i - k = -(x i - y i) by unfold k; ring, Int.natAbs_neg] at hc

theorem mixed_square (hh : 0 < h) (x : Site) (i : Fin 3) :
    mixed h x ^ 2 ≤ sine h (axis (x i).natAbs) *
      fieldKernel (N := 2) betaChi 0 1 h (axis (x i).natAbs) := by
  have hr : IsReading (state h) (fun z => z.val 1) (fieldKernel betaChi 0 1 h) :=
    Kernel.reading (by decide) (by decide) betaChi_pos hh
  rw [mixed_cov hh]
  rcases le_total (x i) 0 with hx | hx
  · simpa using mirror_pair (sine_reading hh) hr 0 x i hx
  · rw [covariance_comm,mul_comm]
    simpa using mirror_pair hr (sine_reading hh) x 0 i hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
