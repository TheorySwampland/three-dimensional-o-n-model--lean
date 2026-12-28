module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Ramp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The same scalar is used for every orbit. Integrating the oriented
ramps realizes the positive kernel without choosing a representative
of its density. Small jumps may have infinite total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open MeasureTheory Filter Set
open scoped Topology

def mass (ρ : Measure ℝ) : ℝ := ∫ v, v ^ 2 / 2 ∂ρ

structure Moment (ρ : Measure ℝ) : Prop where
  finite : Integrable (fun v => v ^ 2) ρ
  positive : 0 < mass ρ

def drift (ρ : Measure ℝ) (L : ℝ → ℝ) (s : ℝ) : ℝ := ∫ v, jump L s v ∂ρ

def reading (ρ : Measure ℝ) (L : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ v, ramp L s v ∂ρ) / mass ρ

variable {ρ : Measure ℝ} {L : ℝ → ℝ}

theorem Regular.ramp_bound (h : Regular L) (s v : ℝ) : ‖ramp L s v‖ ≤ v ^ 2 := by
  rw [Real.norm_of_nonneg (h.ramp_mem s v).1]
  exact (h.ramp_mem s v).2

theorem Regular.integrable_ramp (h : Regular L) (hm : Moment ρ) (s : ℝ) :
    Integrable (ramp L s) ρ :=
  hm.finite.mono' (continuous_ramp h.diff.continuous s).aestronglyMeasurable
    (Eventually.of_forall (h.ramp_bound s))

theorem Regular.reading_mem (h : Regular L) (hm : Moment ρ) (s : ℝ) :
    reading ρ L s ∈ Icc 0 2 := by
  have hh := integral_mono (h.integrable_ramp hm s) hm.finite (fun v => (h.ramp_mem s v).2)
  refine ⟨div_nonneg (integral_nonneg fun v => (h.ramp_mem s v).1) hm.positive.le,
    (div_le_iff₀ hm.positive).mpr ?_⟩
  rw [mass, integral_div, mul_div_cancel₀ _ two_ne_zero]
  exact hh

theorem Regular.deriv (h : Regular L) (hm : Moment ρ) (s : ℝ) :
    Integrable (jump L s) ρ ∧ HasDerivAt (reading ρ L) (drift ρ L s / mass ρ) s := by
  obtain ⟨B, hB, hb⟩ := h.smooth
  have hlim := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := ramp L) (F' := jump L) (bound := fun v => B * v ^ 2) (x₀ := s)
    (s := univ) univ_mem
    (Eventually.of_forall fun t => (h.integrable_ramp hm t).aestronglyMeasurable)
    (h.integrable_ramp hm s) (continuous_jump h.diff.continuous s).aestronglyMeasurable
    (Eventually.of_forall fun v t _ => (Real.norm_eq_abs _).trans_le
      (jump_bound h.diff hB hb t v)) (hm.finite.const_mul B)
    (Eventually.of_forall fun v t _ => ramp_deriv h.diff t v)
  exact ⟨hlim.1, hlim.2.div_const _⟩

theorem Regular.monotone (h : Regular L) (hm : Moment ρ)
    (ha : ∀ s, 0 ≤ drift ρ L s) : Monotone (reading ρ L) :=
  monotone_of_hasDerivAt_nonneg (fun s => (h.deriv hm s).2)
    (fun s => div_nonneg (ha s) hm.positive.le)

/-- One interval of equality suffices to find an interior zero of the
compensated difference integral. -/
theorem Regular.zero (h : Regular L) (hm : Moment ρ) {p q : ℝ} (hpq : p < q)
    (he : reading ρ L q = reading ρ L p) : ∃ s ∈ Ioo p q, drift ρ L s = 0 := by
  obtain ⟨s, hs, hd⟩ := exists_hasDerivAt_eq_slope (reading ρ L) _ hpq
    (fun t _ => (h.deriv hm t).2.continuousAt.continuousWithinAt)
    (fun t _ => (h.deriv hm t).2)
  rw [he, sub_self, zero_div] at hd
  exact ⟨s, hs, (div_eq_zero_iff.mp hd).resolve_right hm.positive.ne'⟩

theorem reading_affine (hm : Moment ρ) (a b s : ℝ) :
    reading ρ (fun u => b + a * u) s = a := by
  unfold reading
  simp_rw [ramp_affine]
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ _ hm.positive.ne'

theorem reading_shift {G : ℝ → ℝ} (ρ : Measure ℝ) {s : ℝ}
    (he : ∀ u, G u - G 0 = L (s + u) - L s) :
    reading ρ G 0 = reading ρ L s := by
  simp only [reading, ramp, zero_add, he]

/-- The physical cluster space need only be first countable in its
subspace topology. -/
theorem continuous_reading {X : Type*} [TopologicalSpace X] {K : Set X}
    [FirstCountableTopology K] {F : X → ℝ → ℝ}
    (hm : Moment ρ) (hr : ∀ P ∈ K, Regular (F P))
    (hc : Continuous (fun q : K × ℝ => F q.1.val q.2)) (s : ℝ) :
    ContinuousOn (fun P => reading ρ (F P) s) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont (v : ℝ) : Continuous (fun P : K => ramp (F P.val) s v) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (P : K) u => F P.val (s + u) - F P.val s)
    exact (hc.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
      (hc.comp (continuous_fst.prodMk continuous_const))
  exact (continuous_of_dominated (F := fun (P : K) => ramp (F P.val) s)
    (fun P => ((hr P.val P.property).integrable_ramp hm s).aestronglyMeasurable)
    (fun P => Eventually.of_forall ((hr P.val P.property).ramp_bound s))
    hm.finite (Eventually.of_forall hcont)).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
