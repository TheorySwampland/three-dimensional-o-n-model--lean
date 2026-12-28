module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Compare continuum singlet transmission with the same scalar line
detected by the lattice heat direction. Upper and lower comparisons
have separate uses. The upper bound on the thermal dimension only
needs one of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum Resolution)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {μ : Spectrum} {Δ e : ℝ}

/-- The two-leg radial return is controlled by the leading direction.
This compares continuum correlations, without specifying a power. -/
def Line.Dominates (L : Line Q) (μ : Spectrum) : Prop :=
  ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∫ x, r ^ x.1 ∂μ .singlet) ≤ C * ⟪L.sphere 1, L.sphere r⁻¹⟫_ℝ

/-- The ordinary two magnetic legs see this line with nonzero weight. -/
def Line.Visible (L : Line Q) (μ : Spectrum) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * ⟪L.sphere 1, L.sphere r⁻¹⟫_ℝ ≤ ∫ x, r ^ x.1 ∂μ .singlet

/-- The radial data refer to a fixed positive multiple of the given
magnetic law. This permits the two-point normalization used in crossing
to differ from the probe normalization defining the lattice cluster. -/
structure Dipole (Q : FieldLaw 2) (Δ : ℝ) (μ : Spectrum) where
  unit : Spacing
  M : MomentFamily 2
  K : Kernel 2
  moments : RepresentsMoments (Q.map (fun ω => unit.val • ω)) M
  separated : RepresentsSeparated M K
  conformal : Conformal K Δ
  covariance : Stress.UnitCovariance (Q.map (fun ω => unit.val • ω)) Δ
  resolution : Resolution (K 4) Δ μ
  spin : Crossing.Spectrum.SpinBound μ
  lower : 1 / 2 < Δ
  upper : Δ ≤ 3 / 4

theorem Line.Dimension.radial (hd : L.Dimension e) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ⟪L.sphere 1, L.sphere r⁻¹⟫_ℝ = r ^ e := by
  rw [hd _ ((one_le_inv₀ hr).mpr hu), Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem Line.Dominates.floor (h : L.Dominates μ) (hd : L.Dimension e)
    (d : Dipole Q Δ μ) : ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  obtain ⟨C,hC⟩ := h
  apply Crossing.threshold_of_power (C := C)
  filter_upwards [hC, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r h₁ h₂ h₃
  refine ⟨d.resolution.axis_integrable h₂ h₃ _, ?_⟩
  rwa [hd.radial h₂ h₃.le] at h₁

theorem Dipole.wick (d : Dipole Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hc : HasFieldLimit atTop (fun i => law ν S z (a i)) Q) :
    WordBound (Q.map (fun ω => d.unit.val • ω)) := by
  let w (δ : Spacing) : Spacing := ⟨d.unit.val * (z δ).val, mul_pos d.unit.property (z δ).property⟩
  refine WordBound.of_tendsto (fieldLimit_map_smul hc (tendsto_const_nhds (x := d.unit.val)))
    (Eventually.of_forall fun i => ?_)
  have hw := Compact.law_wordBound hν hS w (a i)
  rw [law_change ν hS z w] at hw
  simpa only [w, mul_div_cancel_right₀ _ (z _).property.ne'] using hw

theorem Dipole.margin (d : Dipole Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hc : HasFieldLimit atTop (fun i => law ν S z (a i)) Q)
    (h : L.Dominates μ) (hd : L.Dimension e) : e + 1 / 1000 < min (4 * Δ) (11 / 4) :=
  d.resolution.expansion.margin d.moments d.separated d.conformal
    (d.resolution.supported d.moments d.separated (d.wick hν hS hc) d.covariance d.lower d.spin)
    d.lower d.upper (h.floor hd d)

theorem Dipole.lower_bound (d : Dipole Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hc : HasFieldLimit atTop (fun i => law ν S z (a i)) Q)
    (h : L.Visible μ) (hd : L.Dimension e) : 2 * Δ ≤ e := by
  obtain ⟨c,hc',hl⟩ := h
  suffices hr : ∀ᵐ x ∂Measure.dirac (e, (0 : ℕ)), 2 * Δ ≤ x.1 by simpa using hr
  apply Crossing.threshold_of_power (C := Crossing.Wick.cost Δ / c)
  filter_upwards [hl, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r h₁ h₂ h₃
  have hr : 0 < r := h₂
  have hh := d.resolution.axis_bound d.moments d.separated (d.wick hν hS hc)
    d.covariance (by linarith [d.lower]) hr h₃.le
  have hn : 0 ≤ ∫ x, r ^ x.1 ∂μ .charged :=
    integral_nonneg fun _ => (Real.rpow_pos_of_pos hr _).le
  rw [hd.radial hr (by linarith)] at h₁
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac, div_mul_eq_mul_div, le_div_iff₀' hc']
  exact h₁.trans ((le_add_of_nonneg_right (div_nonneg hn zero_le_two)).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
