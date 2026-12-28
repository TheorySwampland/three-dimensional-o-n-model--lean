module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The thermal ring estimate in (7) of `xy-cft/uniqueness.md`.
The radius is rounded before multiplying by the homogeneous mass.
We keep the scale ratio in the limit to retain the constant in
`temperature/window.md` (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter
open scoped Topology

variable {β : ℝ} {T : ℕ → ℝ} {m : ℝ → ℝ} {u : ℕ → ℕ} {L C D h : ℝ}

namespace Ring

variable {E q : ℕ → ℝ}

/-- Every test rate strictly above the logarithmic threshold eventually
exceeds the measured rate. The lower estimate is stated using strict
tests so it also applies to a liminf along a sequence of moving doses. -/
theorem eventually_rate_lt (hu : Tendsto u atTop atTop)
    (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) (hh : 0 < h)
    (hlower : ∀ x < L, ∀ᶠ i in atTop, x < E i)
    (hupper : ∀ᶠ i in atTop,
      E i ≤ C * Real.exp (-D * ⌊h * (u i : ℝ)⌋₊ * m (temperature β T (u i) (q i))))
    {b : ℝ} (hb : Real.log (C / L) / (D * h) < b) :
    ∀ᶠ i in atTop, rate β T m (u i) (q i) < b := by
  have htest : C * Real.exp (-D * h * b) < L := by
    rw [neg_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    exact (div_lt_iff₀' hL).mp <| (Real.log_lt_iff_lt_exp (div_pos hC hL)).mp <|
      (div_lt_iff₀' (mul_pos hD hh)).mp hb
  obtain ⟨x, hx, hxL⟩ := exists_between htest
  have hn : Tendsto (fun i => (u i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  have hr := (tendsto_nat_floor_mul_div_atTop hh.le).comp hn
  have he := (((hr.const_mul (-D)).mul_const b).rexp.const_mul C).eventually_lt_const hx
  filter_upwards [hn.eventually (eventually_gt_atTop 0), he, hlower x hxL, hupper]
    with i hi hi' hlo hup
  by_contra! hbad
  apply (hlo.trans_le hup).not_ge
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le) hi'.le
  have hnonpos : -D * ((⌊h * (u i : ℝ)⌋₊ : ℝ) / u i) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (by positivity)
  have hcomp := mul_le_mul_of_nonpos_left hbad hnonpos
  rw [rate, ← mul_assoc, mul_assoc (-D) _ (u i : ℝ), div_mul_cancel₀ _ hi.ne'] at hcomp
  exact hcomp

/-- Sharp limsup bound in the common lattice units. The two order bounds
justify the real-valued liminf of the pairing and limsup of the rate. -/
theorem limsup_rate_le (hu : Tendsto u atTop atTop)
    (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) (hh : 0 < h)
    (hE : IsBoundedUnder (· ≥ ·) atTop E) (hlower : L ≤ liminf E atTop)
    (hupper : ∀ᶠ i in atTop,
      E i ≤ C * Real.exp (-D * ⌊h * (u i : ℝ)⌋₊ * m (temperature β T (u i) (q i))))
    (hm : IsBoundedUnder (· ≥ ·) atTop (fun i => rate β T m (u i) (q i))) :
    limsup (fun i => rate β T m (u i) (q i)) atTop ≤ Real.log (C / L) / (D * h) := by
  refine le_of_forall_gt fun b hb => ?_
  obtain ⟨a, ha, hab⟩ := exists_between hb
  refine lt_of_le_of_lt (limsup_le_of_le hm.isCoboundedUnder_le ?_) hab
  exact (eventually_rate_lt hu hL hC hD hh
    (fun _ hx => eventually_lt_of_lt_liminf (hx.trans_le hlower) hE)
    hupper ha).mono fun _ hi => hi.le

end Ring

variable {E : ℝ → ℕ → ℝ}

/-- A single positive eventual lower bound for the pairing at every fixed
dose yields a common cap. Only the starting index can depend on the dose. -/
theorem capped_of_ring (hu : Tendsto u atTop atTop)
    (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) (hh : 0 < h)
    (hlower : ∀ q > 0, ∀ᶠ i in atTop, L ≤ E q i)
    (hupper : ∀ q > 0, ∀ᶠ i in atTop,
      E q i ≤ C * Real.exp (-D * ⌊h * (u i : ℝ)⌋₊ * m (temperature β T (u i) q))) :
    Capped β T m u := by
  refine ⟨Real.log (C / L) / (D * h) + 1, fun q hq => ?_⟩
  exact (Ring.eventually_rate_lt (q := fun _ => q) hu hL hC hD hh
    (fun _ hx => (hlower q hq).mono fun _ hi => hx.trans_le hi)
    (hupper q hq) (lt_add_one _)).mono fun _ hi => hi.le

/-- The liminf formulation of (7). For the ring pairing the required
eventual lower boundedness follows from nonnegative Fourier coefficients. -/
theorem capped_of_ring_liminf (hu : Tendsto u atTop atTop)
    (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) (hh : 0 < h)
    (hE : ∀ q > 0, IsBoundedUnder (· ≥ ·) atTop (E q))
    (hlower : ∀ q > 0, L ≤ liminf (E q) atTop)
    (hupper : ∀ q > 0, ∀ᶠ i in atTop,
      E q i ≤ C * Real.exp (-D * ⌊h * (u i : ℝ)⌋₊ * m (temperature β T (u i) q))) :
    Capped β T m u := by
  refine capped_of_ring hu (half_pos hL) hC hD hh ?_ hupper
  intro q hq
  exact (eventually_lt_of_lt_liminf ((half_lt_self hL).trans_le (hlower q hq))
    (hE q hq)).mono fun _ hi => hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
