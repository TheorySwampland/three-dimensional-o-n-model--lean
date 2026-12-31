module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Launch
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Signal
import Mathlib.Tactic.Linarith

/-! Start the comparison at a level depending on the primary law.
The norm at a fixed multiple of the window is taken before letting
that multiple grow. The factor of four in the observation mesh is
removed by the fixed shift at the primary law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory QuantumFieldTheory.SpinField Critical NonGaussian Planar.Scaling
open Thermal.Bond (State)
open Equator.Rigid.Special (primaryLaws)
open Projection (rebase)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N : ℕ → ℕ} {ρ : ℝ}

private theorem start_level {b B c : ℝ} {d : ℕ → ℕ → ℝ} (hb : 0 < b) (hB : b < B)
    (hc : 0 < c) (hl : ∀ᶠ j in atTop, ∀ᶠ i in atTop, c ≤ b^j * d i j) (M : ℝ) :
    ∃ h : ℕ, ∀ᶠ i in atTop, M ≤ B^h * d i (1+h) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).mpr hB)
  have hj : Tendsto (fun h : ℕ => 1+h) atTop atTop := tendsto_atTop_mono
    (fun _ => Nat.le_add_left ..) tendsto_id
  obtain ⟨h,hh,hh'⟩ := ((hj.eventually hl).and
    (ht.eventually_ge_atTop (M/(c/b)))).exists
  refine ⟨h,?_⟩
  filter_upwards [hh] with i hi
  have hi' : c / b ≤ b^h * d i (1+h) := by
    rw [div_le_iff₀ hb,mul_comm _ b,← mul_assoc,← pow_succ',add_comm h]
    exact hi
  refine ((div_le_iff₀ (div_pos hc hb)).mp hh').trans
    ((mul_le_mul_of_nonneg_left hi' (pow_nonneg (div_nonneg (hb.trans hB).le hb.le) _)).trans_eq ?_)
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]

theorem start_at (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop) (hρ : 11/4 < ρ) :
    StartAt (profile ν hS f hN) (mesh_law ν S f N hN) (primaryLaws ν S f) ((2:ℝ)^ρ) := by
  intro i t hi _ Q hQ hl M
  have ha := primary_rebase hν hS hf hN hLate hi hQ hl
  have hu := Projection.rebase_late (hLate.comp hi) t
  have hp (r : ℕ) : 0 < rebase (N ∘ i) t r := Nat.mul_pos (by positivity) (hN (i r))
  obtain ⟨v,hv,h⟩ := realize_subseq hν hS hf hp hu ha
  obtain ⟨c,hc,hc'⟩ := window_lower hν hS hf hQ h
  obtain ⟨j,hj⟩ := start_level (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hρ) hc hc' M
  refine ⟨j,?_⟩
  by_contra! he
  obtain ⟨r,hr,hlow⟩ := (hj.and (hv.tendsto_atTop.eventually he)).exists
  apply hlow.not_ge
  have hrr := profile_rebase ν hS f hN (i ∘ v) (t ∘ v) r (1+j)
  simp only [Function.comp_apply] at hrr
  rw [add_assoc,← hrr]
  exact hr

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
