module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Multiplier
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Floor

/-! The infrared cluster is in the dot-product unit. Read its real
component kernel after multiplication of both spins by `√2`. Only
off-diagonal data enter the four-point comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing Collision
open Mobius Spectrum Filter MeasureTheory
open scoped Topology

variable {Q σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ e : ℝ} {μ : Spectrum}

theorem Resolution.separated_floor (h : Resolution (K 4) Δ μ)
    (hw : WordBound σ) (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hc : Conformal K Δ) (hu : K 2 ![0, 0] ![0, Pi.single 0 1] = 1)
    (hd : 0 < Δ) (g : Sector) (hg : g ≠ .odd) :
    ∀ᵐ x ∂μ g, 2 * Δ ≤ x.1 := by
  apply threshold_of_power (C := 2 * Wick.cost Δ)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr hr'
  change 0 < r at hr
  refine ⟨h.axis_integrable hr (by linarith) g, ?_⟩
  have hi := interior_real hr (by linarith)
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hb : value μ r .singlet + value μ r .charged / 2 ≤ 1 + Wick.cost Δ * r ^ (2 * Δ) := by
    rw [Wick.combine h hi]
    have hp := Wick.price hd hi.1 (he.trans_le hr'.le)
    rw [he] at hp ⊢
    refine le_trans ?_ hp
    rw [← Wick.coefficient_wick]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (separated_wick hm hk hw hc hu l _
        (point_injective.comp hi.frame_injective)) (Wick.coefficient_nonneg l)) (by positivity)
  simp only [value, reduceCtorEq, ite_true, ite_false, zero_add, partialWave_real hr] at hb
  have hn (a : Sector) : 0 ≤ ∫ x, r ^ x.1 ∂μ a :=
    integral_nonneg fun _ => (Real.rpow_pos_of_pos hr _).le
  cases g
  · linarith [hn .singlet, hn .charged]
  · exact (hg rfl).elim
  · linarith [hn .singlet]

theorem Resolution.normalized_support (h : Resolution (K 4) Δ μ) (hw : WordBound Q)
    (hm : RepresentsMoments (Q.map fun ω => Real.sqrt 2 • ω) M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : ∀ t : ℝ, 0 < t → K 2 ![0, 0] ![0, Pi.single 0 t] = t ^ (-2 * Δ))
    (hs : SpinBound μ) (hl : 1 / 2 < Δ) :
    Supported μ ∧ (∀ᵐ x ∂μ .singlet, 2 * Δ ≤ x.1) := by
  have h₁ := hu 1 zero_lt_one
  rw [Real.one_rpow] at h₁
  have he := h.separated_floor (rescale_bound hw (Real.sqrt_nonneg 2)) hm hk hc h₁ (by linarith)
  refine ⟨fun g => ?_, he .singlet (by decide)⟩
  have hp := h.parity hm hk g
  have hz : ∀ᵐ x ∂μ g, x.2 = 0 → 2 * Δ ≤ x.1 := by
    by_cases hg : g = .odd
    · subst g
      filter_upwards [hp] with x hx hzero
      simp [Sector.parity, hzero] at hx
    · exact (he g hg).mono fun _ hx _ => hx
  filter_upwards [hp, hs g, hz] with x hx hspin hzero
  refine ⟨hx, ?_⟩
  by_cases hg : x.2 = 0
  · rw [hg, Nat.cast_zero, zero_add]
    exact le_trans (by linarith) (hzero hg)
  · exact hspin hg

theorem Resolution.normalized_band (h : Resolution (K 4) Δ μ) (hw : WordBound Q)
    (hm : RepresentsMoments (Q.map fun ω => Real.sqrt 2 • ω) M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : ∀ t : ℝ, 0 < t → K 2 ![0, 0] ![0, Pi.single 0 t] = t ^ (-2 * Δ))
    (hs : SpinBound μ) (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4) :
    0 < μ .singlet {x | x.2 = 0 ∧ 2 * Δ ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} := by
  obtain ⟨hp, he⟩ := h.normalized_support hw hm hk hc hu hs hl
  refine lt_of_lt_of_le (h.expansion.scalar_band hm hk hc hp hl hh) (measure_mono_ae ?_)
  filter_upwards [he] with x hx hz
  exact ⟨hz.1, hx, hz.2.2⟩

/-- The numerical margin is available without a contact-term assumption
on the covariance of the unheated cluster. -/
theorem Resolution.normalized_margin (h : Resolution (K 4) Δ μ) (hw : WordBound Q)
    (hm : RepresentsMoments (Q.map fun ω => Real.sqrt 2 • ω) M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ)
    (hu : ∀ t : ℝ, 0 < t → K 2 ![0, 0] ![0, Pi.single 0 t] = t ^ (-2 * Δ))
    (hs : SpinBound μ) (hl : 1 / 2 < Δ) (hh : Δ ≤ 3 / 4)
    (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e + 1 / 1000 < min (4 * Δ) (11 / 4) :=
  h.expansion.margin hm hk hc (h.normalized_support hw hm hk hc hu hs hl).1 hl hh he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
