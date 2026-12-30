module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Amplitude.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum the digit branch estimates with the field probabilities.
After digit refinement a moment of the logarithmic excess converts
small angle information into small conditional pure entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (Config Weight cell width width_nonneg haar slot_congr
  measurable_slot measurable_cell card_pattern region_left region_rest integrable integral_mean
  ends_disjoint)
open Equator.Plane (data block block_sdiff block_mono)
open scoped Topology

variable {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site} {F : Config → ℝ}

variable {k : ℕ} {V p K : ℝ}

theorem weight_cell (p : UniqueCFT.Entropy.Pattern (block k Z)) :
    UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) p =
      ∫ m in cell k Z ⁻¹' {p}, u.law.dens (flat Z) m ∂haar :=
  data_real u (S := flat Z) (measurableSet_cylinder p) fun _ _ h => slot_congr (i := p) h

section Record

variable (c : Equator.Prior.Cut n Z A B T)

include c

/-- Bound for the averaged entropy at digit depth `k`. -/
theorem stage_bound (hV : 0 ≤ V) (k : ℕ) :
    Plane.stage (data (Turn.ensemble u.law)) (layer n) k Z A ≤
      9 * V * min 1 (Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) + 2 * defect u k) +
        17 * Real.exp (-V) + 4 * defect u k ^ 2 * Real.log (2 ^ (A.card * k)) +
          16 * u.law.expect (above u Z A B T V) := by
  let D := u.law.dens (flat Z)
  have cD : Continuous D := u.law.continuous_dens _
  have pD (m : Config) : 0 < D m := u.law.dens_pos _ _
  let e := defect u k
  have he : 0 ≤ e := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg u) (width_nonneg k))))
  let K := 17 * Real.exp (-V) + 4 * e ^ 2 * Real.log (2 ^ (A.card * k))
  let M := fun m => min 1 (price u Z A B m + 2 * e)
  let R := fun m => 9 * V * M m + K + 16 * tail u Z A B T V m
  let S := fun p : UniqueCFT.Entropy.Pattern (block k Z) =>
    UniqueCFT.Entropy.entropy (reduction (PinnedLaw (data (Turn.ensemble u.law)) p) (block k A) (block k B))
  have cM : Continuous M := continuous_const.min ((continuous_price u c).add continuous_const)
  have hR : (fun m => D m * R m) = fun m =>
      9 * V * (D m * M m) + K * D m + 16 * (D m * tail u Z A B T V m) := by
    funext m
    change D m * (9 * V * M m + K + 16 * tail u Z A B T V m) = _
    ring
  have c₁ : Continuous fun m => 9 * V * (D m * M m) := continuous_const.mul (cD.mul cM)
  have c₂ : Continuous fun m => K * D m := continuous_const.mul cD
  have c₃ : Continuous fun m => 16 * (D m * tail u Z A B T V m) :=
    continuous_const.mul (continuous_tail u c V)
  have cR : Continuous fun m => D m * R m := by
    rw [hR]
    exact (c₁.add c₂).add c₃
  have hb (p : UniqueCFT.Entropy.Pattern (block k Z)) :
      UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) p * S p ≤
        ∫ m in cell k Z ⁻¹' {p}, D m * R m ∂haar := by
    have hw := weight_cell u p
    by_cases hp : UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) p = 0
    · rw [hp,zero_mul]
      rw [hp] at hw
      have hz := (integral_eq_zero_iff_of_nonneg (fun m => (pD m).le)
        (integrable cD haar).integrableOn).mp hw.symm
      refine le_of_eq (Eq.symm (integral_eq_zero_of_ae ?_))
      filter_upwards [hz] with m hm
      change D m * R m = 0
      rw [show D m = 0 from hm,zero_mul]
    rw [hw,← integral_mul_const]
    refine setIntegral_mono_on ((integrable cD haar).mul_const _).integrableOn
      (integrable cR haar).integrableOn (measurable_slot k Z p) fun m hm => ?_
    obtain rfl : cell k Z m = p := hm
    refine mul_le_mul_of_nonneg_left ((branch u c hp hV).trans_eq ?_) (pD m).le
    rw [card_pattern]
    change 9 * V * M m + 17 * Real.exp (-V) + 4 * e ^ 2 * Real.log (2 ^ (A.card * k)) + _ = _
    rw [add_assoc (9 * V * M m)]
  have hs : Plane.stage (data (Turn.ensemble u.law)) (layer n) k Z A =
      ∑ p, UniqueCFT.Entropy.weight (data (Turn.ensemble u.law)) p * S p := by
    have ha := block_mono (le_refl k) (region_left c)
    rw [block_sdiff] at ha
    rw [Plane.stage,Pinned.profile_of_subset _ ha]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finiteEntropy,← block_sdiff,← block_sdiff,region_rest c]
  have h₁ : (∫ m, D m ∂haar) = 1 := (integral_mean _ u.law.continuous).trans u.law.one
  rw [hs]
  refine (Finset.sum_le_sum fun p _ => hb p).trans ?_
  have i₁ : Integrable (fun m => 9 * V * (D m * M m) + K * D m) haar :=
    integrable (c₁.add c₂) haar
  rw [Equator.Prior.Amplitude.Schmidt.sum_cells (measurable_cell k Z) (integrable cR haar),hR,
    integral_add i₁ (integrable c₃ haar),
    integral_add (integrable c₁ haar) (integrable c₂ haar),
    integral_const_mul,integral_const_mul,integral_const_mul,h₁,mul_one]
  have h₂ := mul_le_mul_of_nonneg_left (average_min u c (2 * e))
    (show 0 ≤ 9 * V by positivity)
  have h₃ := average_tail u c V
  change (∫ m, D m * tail u Z A B T V m ∂haar) = _ at h₃
  rw [h₃]
  refine (add_le_add (add_le_add h₂ le_rfl) le_rfl).trans_eq ?_
  unfold K
  rw [← add_assoc]

end Record

theorem defect_eq (k : ℕ) :
    defect u k = Real.exp (9 * (rate u * (2 * Real.pi)) * (1/2:ℝ)^k) - 1 := by
  rw [defect,width]
  exact congrArg (fun r => Real.exp r - 1) (by ring)

/-- One inequality for all levels. The last term is the mean excess of
the logarithm of the kernel over the level. -/
theorem record_bound (c : Equator.Prior.Cut n Z A B T) (hV : 0 ≤ V) :
    Quantum.record u.field Z A ≤ 9 * V * min 1 (Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B)) +
      17 * Real.exp (-V) + 16 * u.law.expect (above u Z A B T V) := by
  refine le_of_tendsto_of_tendsto' (Quantum.converges u.field (layer n) Z A)
    (Equator.Prior.Amplitude.Schmidt.level_limit (9 * (rate u * (2 * Real.pi))) V
      (Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B)) A.card (u.law.expect (above u Z A B T V)))
    fun k => ?_
  have h := stage_bound u c hV k
  rwa [defect_eq] at h

theorem expect_level (hp : 1 < p) (hV : 0 < V)
    (hK : (u.law.expect fun σ => above u Z A B T 0 σ ^ p) ≤ K ^ p) :
    u.law.expect (above u Z A B T V) ≤ K ^ p * V ^ (1-p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hc : Continuous fun σ => above u Z A B T 0 σ ^ p :=
    (continuous_above u 0).rpow_const fun _ => Or.inr hp₀.le
  have h := u.law.expect_mono (F := above u Z A B T V)
    (G := fun σ => V ^ (1-p) * above u Z A B T 0 σ ^ p) (continuous_above u V)
    (continuous_const.mul hc) fun σ => by
      have h := Equator.Prior.Amplitude.Schmidt.tail_moment hp (y := Real.log (kernel u Z A B T σ)) hV
      rw [mul_comm] at h
      rw [above,above,sub_zero]
      exact h
  rw [u.law.expect_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hV.le _)).trans_eq ?_)
  exact mul_comm _ _


theorem small (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (u : Mirror n) {Z A B : Finset Sweep.Site} {T : Finset Site},
      Equator.Prior.Cut n Z A B T → ∀ {K : ℝ}, 0 ≤ K →
      (u.law.expect fun σ => above u Z A B T 0 σ ^ p) ≤ K^p →
      Quantum.record u.field Z A ≤ C * (1+K) *
        Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B) ^ (1-1/p) := by
  obtain ⟨C,hC,h⟩ := Equator.Prior.Amplitude.Schmidt.small hp
  refine ⟨C,hC,?_⟩
  intro n u Z A B T c K hK hm
  refine h _ _ _ (Cut.info_nonneg _ _ (ends_disjoint c)) hK fun V hV => ?_
  have h₁ := record_bound u c hV.le
  have h₂ := expect_level u hp hV hm
  have h₃ := mul_le_mul_of_nonneg_left
    (min_le_right 1 (Equator.Prior.cmi (Turn.ensemble u.law) (flat Z) (flat A) (flat B))) (show 0 ≤ 9 * V by positivity)
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Amplitude
end
