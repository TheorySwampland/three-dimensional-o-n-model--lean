module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! # Uniform free predictions for a spherical heat record

The record height absorbs the amplitude and the last physical scale.
The transfer starts at one fixed radius chosen before either of them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Shell (mirror)
open scoped Topology

variable {ν : State} {ρ K R : ℝ} {k : ℕ}

def normalize (ν : State) (ρ K R : ℝ) : Stress.Fixed.Observable :=
  (K * R ^ ρ * D ν R)⁻¹ • (⇑(Unit.U ν 0) : Stress.Fixed.Observable)

theorem normalize_local (ν : State) (ρ K R : ℝ) : Local 1 (normalize ν ρ K R) := by
  let h := heat_local ν
  exact ⟨h.bounded.smul _,fun σ τ he => congrArg ((K * R^ρ * D ν R)⁻¹ * ·) (h.depends he)⟩

theorem normalize_bound (h : 1 ≤ K * R^ρ * D ν R) (σ : SpinConfiguration 2) :
    |normalize ν ρ K R σ| ≤ ‖Unit.U ν 0‖ := by
  have hh := zero_lt_one.trans_le h
  rw [normalize,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)).trans ?_
  exact (Real.norm_eq_abs _).symm.le.trans ((Unit.U ν 0).norm_coe_le_norm _)

theorem normalize_mirror (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (h : 1 ≤ K * R^ρ * D ν R)
    (hd : ∀ t : ℝ, 1 ≤ t → t ≤ R → t^ρ * D ν t ≤ K * R^ρ * D ν R)
    (hk : 2 ≤ k) (hk' : (k : ℝ) ≤ R) :
    (k : ℝ)^ρ * mirror ν (normalize ν ρ K R) k ≤ 2^ρ := by
  have hh := zero_lt_one.trans_le h
  have hl : 1 ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ k-1)
  have ht : ((k-1:ℕ):ℝ) ≤ R :=
    le_trans (by exact_mod_cast Nat.sub_le k 1) hk'
  have hd' : (k:ℝ) ≤ 2 * ((k-1:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ 2*(k-1))
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg k) hd' hρ.le
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hp
  rw [normalize,Shell.mirror_smul,abs_of_pos (inv_pos.mpr hh),mul_left_comm,← div_eq_inv_mul,div_le_iff₀ hh]
  refine (mul_le_mul hp (mirror_le_D hν hk) (Shell.mirror_nonneg ..)
    (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ hl ht) (by positivity)

theorem costs (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ) :
    ∃ (r : ℕ) (C A K₀ : ℝ), Costs r C A ∧ 0 < K₀ ∧ ∀ (R K : ℝ),
      1 ≤ K * R^ρ * D ν R →
      (∀ t : ℝ, 1 ≤ t → t ≤ R → t^ρ * D ν t ≤ K * R^ρ * D ν R) →
      Local r (normalize ν ρ K R) ∧ (∀ σ, |normalize ν ρ K R σ| ≤ K₀) ∧
      ∀ s : ℕ, r ≤ s → (s:ℝ) ≤ R →
        prediction (normalize ν ρ K R) s ≤ K₀ * ((r:ℝ)/s)^ρ := by
  obtain ⟨b,C,A,hC⟩ := Displacement.Posterior.costs Current.bounded_twist
  obtain ⟨F,hF,hf⟩ := Shell.transfers hν Current.bounded_twist hρ.le
  obtain ⟨r,hr,hh⟩ := ((eventually_ge_atTop b).and hf).exists
  have hrc : Costs r C A :=
    ⟨hC.lower.trans hr,hC.pos,hC.exterior_pos,
      fun t ht => hC.inner t (hr.trans ht),fun t ht => hC.outer t (hr.trans ht)⟩
  have hr' : 1 ≤ r := le_trans (by decide) hrc.lower
  have hr₀ : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let B := ‖Unit.U ν 0‖
  let K₀ := ((2*r:ℕ):ℝ) ^ ρ * B + F * ((r:ℝ)^ρ * B + 2^ρ)
  have hb : 0 ≤ B := norm_nonneg _
  have hk : 0 < K₀ := by unfold K₀; positivity
  refine ⟨r,C,A,max K₀ B,hrc,hk.trans_le (le_max_left _ _),fun R K h hd => ?_⟩
  let X := normalize ν ρ K R
  have hX := (normalize_local ν ρ K R).mono hr'
  refine ⟨hX,fun σ => (normalize_bound h σ).trans (le_max_right _ _),fun s hs hrS => ?_⟩
  have hn : 0 < s := by omega
  have hn' : (0:ℝ) < s := by exact_mod_cast hn
  have hbound (t : ℕ) (ht : 0 < t) : prediction X t ≤ B := by
    refine (prediction_le_integral ht hX.bounded.1 (hX.bounded.integrable _)).trans ?_
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hX.bounded.integrable (freeCube t)).abs (integrable_const _)
        (fun σ => normalize_bound h σ)
  rw [Real.div_rpow hr₀.le hn'.le,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hn' ρ),
    mul_comm (prediction _ _)]
  have hp : 1 ≤ (r:ℝ)^ρ := Real.one_le_rpow (by exact_mod_cast hr') hρ.le
  refine le_trans (b := K₀) ?_ ((le_max_left _ _).trans
    (le_mul_of_one_le_right (hk.le.trans (le_max_left _ _)) hp))
  by_cases hsr : s ≤ 2*r
  · refine (mul_le_mul_of_nonneg_left (hbound s hn) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hn'.le (Nat.cast_le.mpr hsr) hρ.le) hb).trans
      (le_add_of_nonneg_right (by positivity))
  have hu := hh s (by omega) X hX.bounded hX.depends (2^ρ) (by positivity)
    (fun t ht ht' => normalize_mirror hν hρ h hd
      (by omega) ((Nat.cast_le.mpr ht').trans hrS))
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hbound r (by omega)) (by positivity)) le_rfl)
    hF.le).trans (le_add_of_nonneg_left (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
