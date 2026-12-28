module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.BoxMoment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
import Mathlib.Algebra.Order.Floor.Semifield

/-! The two windows may coincide. Keep the full dot product, count the
overlap at criticality and remove a small central box only after heating.
The comparison of magnetic units is performed at the original length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (boxDensity boxSum_pos boxDensity_pos)
open Critical.Drop (axial Regular)
open scoped Topology InnerProductSpace

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ : ℝ} {r R : ℕ} {ε : ℝ}

/-- Squared magnetization of the full spin in a lattice box. The
denominator uses the original critical law even at a different temperature. -/
def window (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (σ : SpinConfiguration 2) : ℝ :=
  (∑ x ∈ box R, ∑ y ∈ box R, ⟪(σ x).val, (σ y).val⟫_ℝ) / ((R : ℝ)^3 * boxSum ν R)

theorem continuous_window (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    Continuous (window ν R) :=
  (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_spin 2 x).inner (continuous_spin 2 y)).div_const _

theorem volume (hR : 0 < R) : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
  have h := Stiffness.Compact.box_card_le 1 hR
  norm_num at h
  exact h

theorem window_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ht : IsTranslationInvariant μ) (R : ℕ) :
    (∫ σ, window ν R σ ∂μ.toMeasure) =
      (∑ x ∈ box R, ∑ y ∈ box R, spinTwoPoint μ (y-x)) / ((R : ℝ)^3 * boxSum ν R) := by
  have hi (x y : Site) : Integrable
      (fun σ : SpinConfiguration 2 => ⟪(σ x).val, (σ y).val⟫_ℝ) μ.toMeasure :=
    ((continuous_spin 2 x).inner (continuous_spin 2 y)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold window
  rw [integral_div, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y), integral_spin_inner_eq ht]

/-- The diagonal, including repeated sites, is retained in the source. -/
theorem critical_lower (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) :
    1 ≤ ∫ σ, window ν R σ ∂ν.toMeasure := by
  have hg := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have ht := shifted_overlap_le hg (box R) (box R) 0
  simp only [zero_add] at ht
  rw [window_eq ν (Mesh.input_of_free hν).reflected.stationary, one_le_div
    (mul_pos (pow_pos (Nat.cast_pos.mpr hR) _) (boxSum_pos hν _)),
    NonGaussian.Threshold.boxSum_eq, susceptibility, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (hg d)) ht
  exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ R) 3).trans (Mesh.centered_overlap_lower hd)

/-- In a homogeneous hot state the variance can only be large if the
susceptibility in the double box is large. -/
theorem mass_lower (hν : IsFreeBoundaryState betaChi ν) (hμ : Regular μ)
    (hR : 0 < R) (h : ε ≤ ∫ σ, window ν R σ ∂μ.toMeasure) :
    ε / 27 * boxSum ν R ≤ boxSum μ (2*R) := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hu (x : Site) (hx : x ∈ box R) :
      ∑ y ∈ box R, spinTwoPoint μ (y-x) ≤ boxSum μ (2*R) :=
    sum_spinTwoPoint_le hμ.nonneg fun _ hy => sub_mem_double_box hy hx
  have hk := Finset.sum_le_card_nsmul _ _ _ hu
  rw [nsmul_eq_mul] at hk
  have hm := hk.trans (mul_le_mul_of_nonneg_right (volume hR)
    (susceptibility_pos hμ.nonneg _).le)
  rw [window_eq ν hμ.reflection.stationary,
    le_div_iff₀ (mul_pos (pow_pos hR' _) (boxSum_pos hν _))] at h
  apply le_of_mul_le_mul_left _ (show 0 < 27 * (R : ℝ)^3 by positivity)
  exact le_trans (by ring_nf; exact le_rfl) (h.trans hm)

/-- A common axis test for the heated law and the critical normalization. -/
theorem axial_lower (hν : IsFreeBoundaryState betaChi ν)
    {β : ℝ} (hβ : β ∈ Set.Ioc 0 betaChi) (hR : 0 < R) (hr : r ≤ R)
    (hsmall : boxSum ν r ≤ ε / 54 * boxSum ν R)
    (h : ε ≤ ∫ σ, window ν R σ ∂(XY.freeState β).toMeasure) :
    ε / (27 * 8 * 54) * boxDensity ν R ≤ axial (XY.freeState β) r := by
  have hμ := free_regular hβ
  have hm := mass_lower hν hμ hR h
  have hle : boxSum (XY.freeState β) r ≤ boxSum ν r := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact Finset.sum_le_sum fun x _ =>
      PhaseDiagram.Threshold.free_twoPoint_mono hβ.1.le hβ.2 x
  have hs := Record.Axis.regular_shell hμ (R := 2*R) (by omega) (r := r) (by omega)
    (by linarith only [hle,hsmall,hm])
  refine le_trans ?_ hs
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  simp only [boxDensity, Nat.cast_mul, Nat.cast_two, mul_pow]
  rw [← mul_div_assoc, ← mul_div_assoc, ← div_div _ ((2 : ℝ)^3)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hm]

/-- Starting with a lower bound at one fixed fraction of the length,
find a fixed positive physical separation on the original sequence.
No convergence of heated point evaluations is required. -/
theorem anchor_of_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hu : Tendsto u atTop atTop) {hu' : ∀ i, 0 < u i}
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu' i)))
      atTop (𝓝 Q)) (hd : Scales Q Δ) (hΔ : Δ < 3/2)
    (hβ : ∀ᶠ i in atTop, temperature betaChi T (u i) q ∈ Set.Ioc 0 betaChi)
    {a : ℕ} (ha : 0 < a) (hε : 0 < ε)
    (h : ∀ᶠ i in atTop, ε ≤ ∫ σ, window ν (u i / a) σ ∂(Reheat.row T q (u i)).toMeasure) :
    Reheat.Anchor ν S p T q u hu' := by
  obtain ⟨b,hb,hs⟩ := small_box hν hS hp hu hl hd hΔ ha
    (show 0 < ε / 54 by positivity)
  obtain ⟨c,hc,hp'⟩ := probe_density hν hS hp
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr (ha.trans hb)
  have hC := slidingConstant_pos
  refine ⟨(b : ℝ)⁻¹, by positivity, ε / (27 * 8 * 54) * (c / slidingConstant),
    by positivity, ?_⟩
  filter_upwards [hu.eventually hp', hs, h, hβ,
    ((Nat.tendsto_div_const_atTop ha.ne').comp hu).eventually_gt_atTop 0]
    with i hi hs' hw ht hr
  have hax := axial_lower hν ht hr (Nat.div_le_div_left hb.le ha) hs' hw
  have hden := Long.Outward.density_multiple hν hr (Nat.div_le_self _ _)
  have hz := sq_nonneg (probeUnit ν S p (reciprocal (u i) (hu' i))).val
  rw [Reheat.value, Reheat.row, inv_mul_eq_div, Nat.floor_div_eq_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hax hz)
  rw [mul_left_comm _ (ε / _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hC, mul_assoc, mul_comm _ slidingConstant]
  exact (hi (hu' i)).trans (mul_le_mul_of_nonneg_left hden hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
