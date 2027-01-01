module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict margin below the cut absorbs the polynomial losses
from all repeated roots. The space may be an operator space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_zero kill_sub kill_smul kill_map)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fast_bound {r : ℝ} (hr : 0 < r) {l : List ℝ} {x : ℕ → E}
    (hl : ∀ c ∈ l, 0 ≤ c ∧ c < r) (hx : kill l x = 0) :
    ∃ q ∈ Set.Ioo (0:ℝ) r, ∃ C ≥ (0:ℝ), ∀ n : ℕ, ‖x n‖ ≤ C*q^n := by
  induction l generalizing x with
  | nil =>
    change x = 0 at hx
    subst x
    obtain ⟨q,hq,hq'⟩ := exists_between hr
    exact ⟨q,⟨hq,hq'⟩,0,le_rfl,fun n => by simp⟩
  | cons c l ih =>
    obtain ⟨p,hp,C,hC,h⟩ := ih (x := diff c x)
      (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hx
    obtain ⟨hc,hc'⟩ := hl c List.mem_cons_self
    obtain ⟨q,h₀,hq⟩ := exists_between (max_lt hp.2 hc')
    have hpq := (le_max_left _ _).trans h₀.le
    have hcg := (le_max_right _ _).trans_lt h₀
    let D := max ‖x 0‖ (C/(q-c))
    have hd : ‖x 0‖ ≤ D := le_max_left _ _
    have ht : C ≤ D*(q-c) := (div_le_iff₀ (sub_pos.mpr hcg)).mp (le_max_right _ _)
    have hq₀ := hc.trans_lt hcg
    refine ⟨q,⟨hq₀,hq⟩,D,(norm_nonneg _).trans hd,?_⟩
    intro n
    induction n with
    | zero => simpa only [pow_zero,mul_one] using hd
    | succ n ih' =>
      calc
        ‖x (n+1)‖ = ‖diff c x n + c • x n‖ := by rw [diff,sub_add_cancel]
        _ ≤ ‖diff c x n‖ + c*‖x n‖ := by
          simpa only [norm_smul_of_nonneg hc] using norm_add_le (diff c x n) (c • x n)
        _ ≤ C*q^n + c*(D*q^n) :=
          add_le_add ((h n).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hp.1.le hpq n) hC)) (mul_le_mul_of_nonneg_left ih' hc)
        _ ≤ D*(q-c)*q^n + c*(D*q^n) := add_le_add
          (mul_le_mul_of_nonneg_right ht (pow_nonneg hq₀.le n)) le_rfl
        _ = D*q^(n+1) := by ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
