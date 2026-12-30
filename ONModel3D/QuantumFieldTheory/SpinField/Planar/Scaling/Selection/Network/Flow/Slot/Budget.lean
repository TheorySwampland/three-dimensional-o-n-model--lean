module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds

/-! A local arm has bounded extra endpoint cost and at most linear extra gap size. Its marked weight therefore pays for every spectral radius through energy three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Volume

variable {κ : Type} (F : Frame κ) {u η γ : ℝ} {w : Family}

private theorem volume_le : unitVolume ≤ 5 := by rw [unitVolume_eq]; linarith only [Real.pi_lt_d2]

private theorem rate_le (n : ℕ) :
    gapRate F.ratio.val * (unitVolume * (n * Real.log F.ratio.val)) ≤ n := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right volume_le (Real.log_nonneg F.ratio_ge))
      (gapRate_pos F.ratio.val).le
  calc
    _ = (gapRate F.ratio.val * (unitVolume * Real.log F.ratio.val)) * n := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) (h.trans (gapRate_pay F.ratio.val))

theorem size_ring (n : ℕ) :
    size F (Flow.ring (0,scale F n) n) ≤ 7 + 2*n := by
  let q : Sphere := (0,scale F n)
  let v := Flow.ring q n
  have hh : gaps v.2 2 ≤ unitVolume * Real.log (2 / (scale F n).val) := by
    rw [← omega_single 0 (scale F n).property ((scale_le_one F n).trans one_le_two)]
    refine omega_dom (fun i => ?_) (fun i => (v.2 i).first_pos) (fun _ => (scale F n).property) 2
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact ⟨(),rfl,le_rfl⟩
  have hB : 0 < F.ratio.val := F.ratio.property
  rw [scale_val,div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity),Real.log_pow,mul_add] at hh
  have hc : unitVolume * Real.log 2 ≤ 5 := by
    have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
    exact (mul_le_of_le_one_right unitVolume_pos.le h₂).trans volume_le
  have he := mul_le_mul_of_nonneg_left hh (gapRate_pos F.ratio.val).le
  rw [mul_add] at he
  have ht : gapRate F.ratio.val * (unitVolume * Real.log 2) ≤ 5 :=
    (mul_le_mul_of_nonneg_left hc (gapRate_pos _).le).trans
      (mul_le_of_le_one_left (by norm_num) (gapRate_le_one _))
  have h₁ : (v.1 : ℝ) ≤ 1 := by exact_mod_cast card_ring q n
  rw [size,count_ring]
  linarith only [ht,he,h₁,rate_le F n]

variable {F} (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w)
include h hu hw

theorem size_shrink (n : ℕ) :
    size F (shrinkBy (scale F n) w) ≤ size F w + 8*n := by
  have hg := gaps_shrink_le hw h.one hu (scale_le_one F n)
  rw [scale_val,inv_inv,Real.log_pow] at hg
  have he := mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le
  have hc : count (shrinkBy (scale F n) w).2 = count w.2 := count_scale _ _
  rw [size,size,hc,show ((shrinkBy (scale F n) w).1:ℝ) = (w.1:ℝ) from rfl]
  linarith only [he,rate_le F n]

theorem size_arm (n : ℕ) : size F (arm F n w) ≤ size F w + 20*((n:ℝ)+1) := by
  have hs := size_shrink h hu hw (n+1)
  push_cast at hs
  unfold arm
  exact (size_join F _ _).trans (by
    linarith only [hs,size_ring F n,Nat.cast_nonneg (α := ℝ) n])

omit h hu hw in
theorem amp_arm (F : Frame κ) (n : ℕ) (w : Family) :
    F.diagram.amp (arm F n w) ≤ max 1 F.cost * (markPrice F.ratio.val)^n * F.diagram.amp w := by
  let q : Sphere := (0,scale F n)
  have hc : F.cost^(Flow.ring q n).1 ≤ max 1 F.cost := by
    have h := pow_le_pow_left₀ F.cost_pos.le (le_max_right 1 F.cost) (Flow.ring q n).1
    exact h.trans ((pow_le_pow_right₀ (le_max_left _ _) (card_ring q n)).trans_eq (pow_one _))
  have hcount : count (arm F n w).2 = n + count w.2 := by
    rw [arm,count_join,count_ring]
    exact congrArg (n + ·) (count_scale _ _)
  have hm := markPrice_pos F.ratio.property
  have hC := F.cost_pos
  change F.cost^((Flow.ring q n).1+w.1) * markPrice F.ratio.val^count (arm F n w).2 ≤
    _ * (F.cost^w.1 * markPrice F.ratio.val^count w.2)
  rw [hcount,pow_add,pow_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)).trans_eq
    (by ring)

/-- A summable bound after multiplying by the spectral weight. -/
theorem price_arm (hη : 0 ≤ η) (hη' : η ≤ 1/10) (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3)
    (n : ℕ) : γ^(n+1) * price F η (arm F n w) ≤
      (F.ratio.val^3 * max 1 F.cost * Real.exp 2) * (1/4)^n * price F η w := by
  have hm := markPrice_pos F.ratio.property
  have hB : 0 < F.ratio.val := F.ratio.property
  have hC := F.cost_pos
  have hx : Real.exp (η * size F (arm F n w)) ≤
      Real.exp (η * size F w) * (Real.exp 2 * Real.exp (n*2)) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_right hη' (by positivity : 0 ≤ 20*((n:ℝ)+1))
    linarith only [he,mul_le_mul_of_nonneg_left (size_arm h hu hw n) hη]
  have ht : (F.ratio.val^3)^n * (markPrice F.ratio.val^n * Real.exp (n*2)) ≤ (1/4)^n := by
    rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity)]
    have hf := markPrice_pay hB n
    rw [mul_pow] at hf
    linarith only [hf]
  change γ^(n+1) * (F.diagram.amp (arm F n w) * Real.exp (η * size F (arm F n w))) ≤ _
  calc
    _ ≤ (F.ratio.val^3)^(n+1) *
        ((max 1 F.cost * (markPrice F.ratio.val)^n * F.diagram.amp w) *
          (Real.exp (η * size F w) * (Real.exp 2 * Real.exp (n*2)))) :=
      mul_le_mul (pow_le_pow_left₀ hγ hl _)
        (mul_le_mul (amp_arm F n w) hx (Real.exp_pos _).le
          (mul_nonneg (by positivity) (F.diagram.pos _).le))
        (mul_nonneg (F.diagram.pos _).le (Real.exp_pos _).le) (by positivity)
    _ = (F.ratio.val^3 * max 1 F.cost * Real.exp 2) *
        ((F.ratio.val^3)^n * (markPrice F.ratio.val^n * Real.exp (n*2))) * price F η w := by
      change _ = _ * (F.diagram.amp w * Real.exp (η * size F w))
      rw [pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      (price_pos _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
