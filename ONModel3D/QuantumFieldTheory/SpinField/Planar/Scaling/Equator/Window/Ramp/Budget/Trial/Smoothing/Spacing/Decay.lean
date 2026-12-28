module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Move
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the starting scale before the actual windows. The
zeroth-order estimate covers its full cost. At shorter separations
the same estimate already suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

private theorem start_scale (a : Growth ν α C) {P M : ℝ} (hM : 0 < M)
    (hl : 1 ≤ l) (hk : 1 ≤ k) (hn : k*l ≤ n) (b : ℕ)
    (h : P ≤ M * (amplitude ν (k*l) / amplitude ν r)) :
    ((k*l:ℕ):ℝ)^(b+3) * P ≤
      ((k:ℝ)^b * M*C) * ((l:ℝ)^b * (n:ℝ)^3 * (amplitude ν n / amplitude ν r)) := by
  have h₁ := transport a (Nat.mul_pos hk hl) hn
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (div_nonneg (amplitude_pos a.free (k*l)).le (amplitude_pos a.free r).le)
  have h₃ : ((k*l:ℕ):ℝ)^3 * (amplitude ν (k*l) / amplitude ν r) ≤
      C * (n:ℝ)^3 * (amplitude ν n / amplitude ν r) := by
    refine h₂.trans_eq ?_
    rw [mul_assoc,div_mul_div_cancel₀ (amplitude_pos a.free _).ne']
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((k*l:ℕ):ℝ)^(b+3))).trans ?_
  rw [pow_add]
  calc
    _ = ((k*l:ℕ):ℝ)^b * M * (((k*l:ℕ):ℝ)^3 *
        (amplitude ν (k*l) / amplitude ν r)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ ((k*l:ℕ):ℝ)^b * M)).trans_eq (by rw [Nat.cast_mul,mul_pow]; ring)

theorem bounds (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hm : Mirrors ν k B) (hk : 1 ≤ k) (hb : 1 ≤ B) (b : ℕ) :
    ∃ M : ℝ, 0 < M ∧ Bounds ν b M := by
  obtain ⟨K,D,A,hK,hD,hA,htr⟩ := transfer a ht hm hk hb b
  obtain ⟨M₀,hM₀,h₀⟩ := base a ht hm hk hb
  obtain ⟨M,hM,h⟩ := initial a ht hM₀ h₀ b
  have hc := a.constant_pos
  refine ⟨max (M * ((16*K:ℕ):ℝ)^b) (D * (((8*K:ℕ):ℝ)^b*M*C + A)),
    lt_of_lt_of_le (by positivity) (le_max_right ..),?_⟩
  intro r n s u ι _ X hr hn hs hu hx
  let R := r+b*s
  let m := 8*(K*R)
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right ..)
  have h₁ : 0 < ((8*n:ℕ):ℝ) := by positivity
  have h₂ : 0 < (amplitude ν (8*n) / amplitude ν r) :=
    div_pos (amplitude_pos a.free _) (amplitude_pos a.free _)
  rcases le_total (8*n) (2*m) with hl|hl
  · have hlen : 8*n ≤ 16*K*R := by
      exact hl.trans_eq (by unfold m; ring)
    refine (h hr hn hs hu hx).trans (mul_le_mul_of_nonneg_right ?_ h₂.le)
    exact (absorb_length hM.le (by omega) hlen b).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) h₂.le)
  have hrk := Nat.le_mul_of_pos_left R (by omega : 0 < K)
  have hks : 2 ≤ K*R := hK.trans (Nat.le_mul_of_pos_right _ hR)
  have hp := h hr hks hrk hu hx
  have hh := htr (X := X) (n := 8*n) hr hl hu hx
  have he : 8*K*R = m := Nat.mul_assoc _ _ _
  have hz : 8*K*R ≤ 8*n := he.le.trans (by omega)
  have hq := start_scale (r := r) (P := predictionSum X u b m) a hM hR (by omega : 1 ≤ 8*K) hz b (by rw [he]; exact hp)
  rw [he] at hq
  apply le_of_mul_le_mul_left _ (pow_pos h₁ (b+3))
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hq le_rfl)
    hD.le).trans_eq ?_)
  unfold R
  rw [pow_add,div_pow]
  have h₃ := amplitude_pos a.free r
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
