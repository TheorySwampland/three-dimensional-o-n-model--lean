module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the magnetic site at its own physical radius. At
distances of a few lattice spacings the pointwise spin bound
is already sufficient. A uniform estimate for the fixed marks
uses their original, integer terminal length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Hole Packing Rate bundle)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

open Mixed (Symbol magnetic slot)
open Selection.Observation.Estimate.Single (spin)
open Window.Ramp.Budget.Plan.Scale (leg leg_pos)
open Equator.Quiet.Profile.Count (estimate outer_leg)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection.Mixing (Priced)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C β K t v : ℝ}

def Magnetic (ν : ProbabilityMeasure (SpinConfiguration 2)) (C β D : ℝ) :=
  ∀ t ≥ (0:ℝ), ∀ v ∈ Ioc (0:ℝ) 1, ∀ k,
    Quote C ⌊v*exp t⌋₊ (Mixed.magnetic ν t k) (D * v^(-β))

theorem short_magnetic (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hb : 0 < β) (hK : 0 < K)
    (he : ∀ r ∈ Ioc (0:ℝ) 1, 1 ≤ r*exp t → leg ν ⌊r*exp t⌋₊ ≤ K * amp ν t * r^(-β))
    (hv : 0 < v) (hq : ⌊v*exp t⌋₊ < 5) :
    (amp ν t)⁻¹ ≤ (K * (1/5:ℝ)^(-β) / leg ν 1) * v^(-β) := by
  have hp := exp_pos t
  have ha := amp_pos ν t
  have hl := leg_pos hν 1
  have h₁ : 1 / exp t ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (one_le_exp ht)⟩
  have h := he _ h₁ (div_mul_cancel₀ _ hp.ne').ge
  rw [div_mul_cancel₀ _ hp.ne', Nat.floor_one] at h
  have ht' : v * exp t < 5 := by exact_mod_cast Nat.lt_of_floor_lt hq
  have hu : 1 / 5 * v ≤ 1 / exp t := (le_div_iff₀ hp).mpr (by linarith only [ht'])
  have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 / 5 * v) hu (neg_nonpos.mpr hb.le)
  rw [Real.mul_rpow (by norm_num) hv.le] at hr
  have hd := h.trans (mul_le_mul_of_nonneg_left hr (mul_pos hK ha).le)
  field_simp
  linarith only [hd]

theorem adaptive (hν : IsFreeBoundaryState betaChi ν) (hC : Rate C) :
    ∃ β ∈ Ioo (1/2 : ℝ) (3/4), ∃ D > 0, Magnetic ν C β D := by
  obtain ⟨E⟩ := estimate hν
  obtain ⟨β, hb, K, hK, he⟩ := outer_leg hν
  let D := max (C * E.B * K) (K * (1/5:ℝ)^(-β) / leg ν 1)
  have hD : 0 < D := lt_of_lt_of_le (mul_pos (mul_pos hC.pos E.positive) hK) (le_max_left ..)
  refine ⟨β, hb, D, hD, fun t ht v hv k =>
    ⟨Mixed.magnetic_bounded .., Mixed.magnetic_supported .., ?_, ?_⟩⟩
  · intro hq
    have ha := amp_pos ν t
    have hu : 1 ≤ v * exp t :=
      le_trans (by exact_mod_cast (show 1 ≤ ⌊v*exp t⌋₊ by omega))
        (Nat.floor_le (mul_pos hv.1 (exp_pos _)).le)
    rw [Mixed.magnetic, prediction_smul, abs_of_pos (inv_pos.mpr ha)]
    have hh := (E.predict _ (by omega : 1 ≤ ⌊v*exp t⌋₊) k).trans
      (mul_le_mul_of_nonneg_left (he _ ht _ hv hu) E.positive.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (inv_pos.mpr ha).le) hC.pos.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg hv.1.le _))
    exact le_of_eq (by field_simp)
  intro hq σ
  have hu : |spin k σ| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans_eq (norm_eq_of_mem_sphere _)
  rw [Mixed.magnetic, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (amp_pos _ _))]
  exact (mul_le_of_le_one_right (inv_pos.mpr (amp_pos _ _)).le hu).trans
    ((short_magnetic hν ht (by linarith only [hb.1]) hK (he t ht) hv.1 hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hv.1.le _)))

theorem fixed {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hC : Rate C) (ht : Tendsto t u atTop)
    (hx : PowerPrice u (terminal ∘ t) X 3) (hv : v ∈ Ioc (0:ℝ) 1) :
    ∃ B > 0, ∀ᶠ j in u, ∀ k, Quote C ⌊v * terminal (t j)⌋₊ (slot ν (t j) (X j) k) B := by
  obtain ⟨P, hP, hp⟩ := hx
  obtain ⟨β, _, D, hd, he⟩ := Mixed.magnetic_price (u := u) hν
  let B := max (P / v^3) (D * v^(-β))
  have hB : 0 < B := lt_of_lt_of_le (div_pos hP (pow_pos hv.1 _)) (le_max_left ..)
  have hr := ((Gap.fraction_grows tendsto_id hv.1).comp (tendsto_terminal.comp ht)).eventually_ge_atTop 5
  refine ⟨C * B, mul_pos hC.pos hB, ?_⟩
  filter_upwards [hr, hp v hv.1, eventually_all.mpr (fun k => he ht k v hv)] with j hj h₁ h₂
  rintro (_ | k)
  · exact ⟨h₁.1, h₁.2.1, fun _ => mul_le_mul_of_nonneg_left
      (h₁.2.2.trans (le_max_left ..)) hC.pos.le, fun h => (h.not_ge hj).elim⟩
  exact ⟨(h₂ k).1, (h₂ k).2.1, fun _ => mul_le_mul_of_nonneg_left
    ((h₂ k).2.2.trans (le_max_right ..)) hC.pos.le, fun h => (h.not_ge hj).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
