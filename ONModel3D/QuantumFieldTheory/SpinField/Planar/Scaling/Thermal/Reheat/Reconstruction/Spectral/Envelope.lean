module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mode
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-! Integrability at real radii approaching zero and one controls all
complex radii in the punctured disk. The lower radius is retained
because the spin-zero floor has not yet been proved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter MeasureTheory Crossing Crossing.Mobius Crossing.Spectrum
open scoped Topology

def Envelope (μ : Spectrum) : Prop :=
  ∀ g, (∃ᶠ r in 𝓝[>] (0:ℝ), Integrable (fun x => r ^ x.1) (μ g)) ∧
    ∃ᶠ r in 𝓝[<] (1:ℝ), Integrable (fun x => r ^ x.1) (μ g)

variable {μ : Spectrum} {ξ : ℂ}

private theorem continuous_mode (hξ : ξ ≠ 0) (x : ℝ × ℕ) :
    ContinuousAt (fun z => partialWave z x) ξ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have ha : ContinuousAt (fun z : ℂ => Real.cos z.arg) ξ := by
    refine (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hn).congr
      (Eventually.mono (eventually_ne_nhds hξ) fun z hz => (Complex.cos_arg hz).symm)
  have hc : ContinuousAt (fun z : ℂ => zonal x.2 z.arg) ξ :=
    (Polynomial.shiftedLegendre x.2).continuousAt_aeval.comp
      ((continuousAt_const.sub ha).div_const 2)
  exact (continuous_norm.continuousAt.rpow_const (.inl hn)).mul hc

private theorem continuous_wave (hξ : ξ ≠ 0) : Continuous (partialWave ξ) := by
  have hp : Continuous (fun x : ℝ × ℕ => ‖ξ‖ ^ x.1) :=
    continuous_const.rpow continuous_fst fun _ => .inl (norm_ne_zero_iff.mpr hξ)
  have hq : Continuous (fun l : ℕ => zonal l ξ.arg) := continuous_of_discreteTopology
  exact hp.mul (hq.comp continuous_snd)

private theorem majorant {r R : ℝ} (hr : 0 < r) (hl : r ≤ ‖ξ‖) (hu : ‖ξ‖ ≤ R)
    (x : ℝ × ℕ) : ‖partialWave ξ x‖ ≤ r ^ x.1 + R ^ x.1 := by
  have hb : |zonal x.2 ξ.arg| ≤ 1 := by
    rw [← angular_cos]
    exact abs_angular_le _ _ fun _ _ _ => Real.abs_cos_le_one _
  rw [partialWave,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) hb).trans ?_
  rcases le_total x.1 0 with h|h
  · exact (Real.rpow_le_rpow_of_nonpos hr hl h).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ((norm_nonneg _).trans hu) _))
  · exact (Real.rpow_le_rpow (norm_nonneg _) hu h).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))

private theorem Envelope.control (h : Envelope μ) (hξ : Interior ξ) (g : Sector) :
    ∃ f : ℝ × ℕ → ℝ, Integrable f (μ g) ∧
      ∀ᶠ z in 𝓝 ξ, ∀ x, ‖partialWave z x‖ ≤ f x := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < ‖ξ‖ :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (norm_pos_iff.mpr hξ.1)))
  obtain ⟨r,hi,hr,hl⟩ := ((h g).1.and_eventually hl).exists
  obtain ⟨R,hj,hu⟩ := ((h g).2.and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hξ.2))).exists
  refine ⟨_,hi.add hj,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hl),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with z hz hz'
  exact majorant hr hz.le hz'.le

theorem Envelope.integrable (h : Envelope μ) (hξ : Interior ξ) (g : Sector) :
    Integrable (partialWave ξ) (μ g) := by
  obtain ⟨f,hf,hb⟩ := h.control hξ g
  exact hf.mono' (continuous_wave hξ.1).aestronglyMeasurable
    (Eventually.of_forall hb.self_of_nhds)

theorem Envelope.continuous (h : Envelope μ) (hξ : Interior ξ) (g : Sector) :
    ContinuousAt (fun z => Spectrum.value μ z g) ξ := by
  obtain ⟨f,hf,hb⟩ := h.control hξ g
  have hi : Tendsto (fun z => ∫ x, partialWave z x ∂μ g) (𝓝 ξ)
      (𝓝 (∫ x, partialWave ξ x ∂μ g)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf ?_
    · exact (eventually_ne_nhds hξ.1).mono fun z hz =>
        (continuous_wave hz).aestronglyMeasurable
    · exact hb.mono fun _ hz => Eventually.of_forall hz
    · exact Eventually.of_forall fun x => (continuous_mode hξ.1 x).tendsto
  exact hi.const_add _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
