module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First fix the requested window and a small discount, then
pick the outer window. It supplies the extra power for the end effects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {s : ι}
    {ρ γ L : ℝ} {D m : ℕ}

theorem discount_choice (hρ : 0 < ρ) (hL : 0 ≤ L) :
    ∃ γ > (0:ℝ), γ < ρ ∧ γ*L ≤ 1/8 := by
  let γ := min (ρ/2) ((1/8) / (1+L))
  have h : 0 < γ := by unfold γ; positivity
  have h₀ : γ ≤ ρ/2 := min_le_left _ _
  have h₁ : γ * (1+L) ≤ 1/8 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨γ,h,h₀.trans_lt (half_lt_self hρ),by linarith only [h₁,h]⟩

theorem segment_choice (hγ : 0 < γ) (L : ℝ) (m : ℕ) :
    ∀ᶠ D : ℕ in atTop, L ≤ D ∧ (m:ℝ)+1 ≤ γ * D := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  exact (ht.eventually_ge_atTop L).and ((ht.const_mul_atTop hγ).eventually_ge_atTop _)

theorem inside {i : ℤ} (hγ : 0 ≤ γ) (h₀ : 0 ≤ window a s)
    (hL : γ*L ≤ 1/8) (hD : L ≤ D) (hi : (i.natAbs:ℝ) ≤ L * window a s) :
    i.natAbs ≤ depth a D s ∧ discount γ i ≤ rate a (-1/8) s := by
  have he := (mul_le_mul_of_nonneg_right hD h₀).trans (lower_depth a D s)
  refine ⟨Nat.cast_le.mp (hi.trans he),?_⟩
  rw [discount, rate, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi hγ, mul_le_mul_of_nonneg_right hL h₀]

theorem outside (hγ : 0 ≤ γ) (h₀ : 0 ≤ window a s) (hD : (m:ℝ)+1 ≤ γ * D) :
    exp (-γ * depth a D s) ≤ rate a (m+1) s := by
  rw [rate, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hD h₀, mul_le_mul_of_nonneg_left
    (lower_depth a D s) hγ]

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K B C δ d r : ℝ}

/-- One finite linearized comparison. The level maximizing the
requested error can depend on the visit. Only the three-row response
identity and coefficient proximity are required of the actual matrix. -/
def Test (H G X : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ι → ℝ) (s : ι) (m D : ℕ) (K ρ L B C δ d r : ℝ) : Prop :=
  ∃ (P : H →L[ℝ] X) (A A' : ℤ → H × H × H →L[ℝ] G) (z : ℤ → H) (i : ℤ),
    Nonempty (Local A P ρ K) ∧ (∀ j, ‖A j‖ ≤ K) ∧
    Segment A A' P (depth a D s) z B (C * (‖r‖ + rate a (m+1) s)) δ ∧
    (i.natAbs:ℝ) ≤ L * window a s ∧ ‖d‖ ≤ C * ‖z i‖

theorem Test.bound (h : Test H G X a s m D K ρ L B C δ d r)
    (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hγ : 0 < γ) (hρ : γ < ρ) (hL : γ*L ≤ 1/8) (hD : L ≤ D)
    (hm : (m:ℝ)+1 ≤ γ*D) (hw : 0 ≤ window a s)
    (he : inverseCost γ ρ K * δ * exp γ ≤ 1/2) :
    ‖d‖ ≤ C * (2*inverseCost γ ρ K) * (C + K*B) *
      (rate a (-1/8) s * (‖r‖ + rate a (m+1) s)) := by
  obtain ⟨P,A,A',z,i,⟨L₀⟩,hA,hs,hi,hd⟩ := h
  obtain ⟨hi₀,hi₁⟩ := inside hγ.le hw hL hD hi
  have hu := (L₀.kernel.inverse hγ hρ hK.le).interior hγ.le hK.le hδ hA he hs hi₀
  have ht := (outside hγ.le hw hm).trans
    (le_add_of_nonneg_left (norm_nonneg r))
  have hc := inverseCost_pos hγ hρ hK
  have hr := (rate_pos a ((m:ℝ)+1) s).le
  refine hd.trans (le_trans (mul_le_mul_of_nonneg_left hu hC) ?_)
  let Z := ‖r‖ + rate a (m+1) s
  have hz : 0 ≤ Z := add_nonneg (norm_nonneg r) hr
  have h₁ := add_le_add_right (mul_le_mul_of_nonneg_left ht
    (mul_nonneg hK.le hB)) (C * Z)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*inverseCost γ ρ K by positivity)
  have h₃ := mul_le_mul h₂ hi₁ (discount_pos _ _).le (by unfold Z; positivity)
  refine (mul_le_mul_of_nonneg_left h₃ hC).trans_eq ?_
  unfold Z
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
