module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric decay from a two-scale bound after a fixed threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Filter
open scoped Topology

theorem smaller {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ C * a^n < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').const_mul C
  rw [mul_zero] at ht
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists

theorem near {x y z : ℝ} (hx : x < 1) (hy : y < 1) (hz : z < 1) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ x < ρ^n ∧ y < ρ^n ∧ z < ρ^n := by
  have ht : Tendsto (fun ρ : ℝ => ρ^n) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuousAt_id.tendsto (x := (1:ℝ))).pow n |>.mono_left nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))).and
    ((ht.eventually (lt_mem_nhds hx)).and ((ht.eventually (lt_mem_nhds hy)).and
      (ht.eventually (lt_mem_nhds hz))))).exists.imp fun _ h => ⟨h.1.2,h.1.1,h.2⟩

theorem absorb {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (C : ℝ) :
    ∀ᶠ w : ℕ in atTop, 4*C*a^w ≤ b^(w+1) := by
  have hb' := ha.trans_lt hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb'.le)
    ((div_lt_one hb').mpr hb)).const_mul (4*C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb')] with w hw
  rw [pow_succ',← div_le_iff₀ (pow_pos hb' _),mul_div_assoc,← div_pow]
  exact le_of_lt hw

theorem descend {D ρ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {L T p n₀ : ℕ} (hL : 0 < L) (hp : 0 < p) :
    ∃ B ≥ (1:ℝ), ∀ (X : ℕ → ℝ) (Z : ℝ), (∀ n, 0 ≤ X n) → 0 ≤ Z →
      (∀ n, X n ≤ D^n * Z) →
      (∀ w ≥ n₀, ∀ v < L+T,
        X (L*w+(T*w+v))^p ≤ (ρ^(L*w+(T*w+v)))^p * (X (T*w+v)^p + Z^p) / 2) →
      ∀ n, X n ≤ B * ρ^n * Z := by
  let N := (L+T)*(n₀+1)
  let B := (D/ρ)^N
  have h : 1 ≤ D/ρ := (one_le_div hρ).mpr (hρ'.le.trans hD)
  have hB : 1 ≤ B := one_le_pow₀ h
  have hB' := zero_lt_one.trans_le hB
  refine ⟨B,hB,fun X Z hx hz hc hs n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · refine (hc n).trans (mul_le_mul_of_nonneg_right ?_ hz)
      rw [← div_le_iff₀ (pow_pos hρ _),← div_pow]
      exact pow_le_pow_right₀ h hn
    let w := n/(L+T)
    let v := n%(L+T)
    have hw : n₀+1 ≤ w := (Nat.le_div_iff_mul_le (by omega : 0 < L+T)).mpr
      (by rw [Nat.mul_comm]; exact le_of_not_ge hn)
    have hv : v < L+T := Nat.mod_lt _ (by omega)
    have he : L*w+(T*w+v) = n := by
      rw [← add_assoc,← Nat.add_mul,add_comm]
      exact Nat.mod_add_div n (L+T)
    have hu : T*w+v < n := he ▸ Nat.lt_add_of_pos_left (Nat.mul_pos hL (by omega))
    have hy := (ih _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB'.le (pow_le_one₀ hρ.le hρ'.le)) hz)
    have hs' := hs w (by omega) v hv
    rw [he] at hs'
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    refine hs'.trans ?_
    rw [mul_comm B _,mul_assoc,mul_pow]
    have h₁ := pow_le_pow_left₀ (hx _) hy p
    have h₂ := pow_le_pow_left₀ hz (le_mul_of_one_le_left hz hB) p
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
