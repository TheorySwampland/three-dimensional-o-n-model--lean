module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Scale

/-! Unused labels suppress all accumulated merge errors even after paying the factorial and dimension costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee

open Finset

variable {n d m J a : ℕ} {b X Z ε c L Y ρ : ℝ}

open Cumulant (initial branch)
open Cumulant.Model (Param Large choice)
open Merge (Levels scale width errors)
open Signed (terminal)

variable {ι : Type} [Fintype ι] {D : Finset (Finset (Option ι))}

theorem scale_eq (P : Param) (m : ℕ) (Z : ℝ) :
    scale P m Z * width P m P.J =
      ((P.d:ℝ)^2 * (2 * P.d : ℕ))^P.d * terminal P m Z := by
  rw [scale, terminal_eq]
  ring

theorem scale_le {P : Param} (hp : P.Fits) (hj : Levels P.M P.L P.J)
    (hd : (P.d:ℝ) ≤ n) (hn : 2 ≤ (n:ℝ)) (hz : 0 ≤ Z) (m : ℕ) :
    scale P m Z ≤ (n:ℝ)^(4*P.d) * terminal P m Z := by
  have hs : 0 ≤ scale P m Z := by
    have := hp.β
    have := hp.one
    unfold scale
    positivity
  have hw : 1 ≤ width P m P.J := Real.one_le_rpow
    ((one_le_div (by have := hp.M_pos; positivity)).2 hj.low) (mul_nonneg hp.ρ (Nat.cast_nonneg _))
  refine (le_mul_of_one_le_right hs hw).trans ?_
  rw [scale_eq,pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (Signed.terminal_nonneg hp m hz)
  push_cast
  calc
    _ ≤ (n:ℝ)^2 * (n * n) := by gcongr
    _ = _ := by ring

theorem errors_nonneg {P : Param} (hp : P.Fits) (m : ℕ) : 0 ≤ errors P m := by
  refine sum_nonneg fun t _ => ?_
  have := hp.one
  have := hp.L
  have : 0 < P.cut (t+1) := hp.M_pos.trans_le (hp.cut_ge _)
  unfold Cumulant.Model.fault width
  positivity

theorem errors_le {P : Param} (hp : P.Fits) (hs : P.Small) (hj : Levels P.M P.L P.J)
    (hρ : 1 ≤ P.ρ) (hd : 2*m ≤ P.d) (hM : (P.M:ℝ) = (n:ℝ)^20) (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ)^(4*P.d) * errors P m ≤ remainder n P.d := by
  have he := Merge.errors_extra hp hs hj hρ (show m + (P.d-m) ≤ P.d by omega)
  rw [hM, ← pow_mul] at he
  rw [remainder, ← one_div, le_div_iff₀ (by positivity), mul_comm _ (errors _ _),
    mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn
    (show 4*P.d + 500*P.d ≤ 20*(60*(P.d-m)) by omega)) (errors_nonneg hp m)).trans he

theorem relative {P : Param} (hp : P.Fits) (hs : P.Small) (hj : Levels P.M P.L P.J)
    (hρ : 1 ≤ P.ρ) (hd : 2*m ≤ P.d) (hM : (P.M:ℝ) = (n:ℝ)^20)
    (hn : 2 ≤ (n:ℝ)) (hdn : P.d ≤ n) (hz : 0 ≤ Z)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ b) :
    w * scale P m Z * errors P m ≤ b * remainder n P.d * terminal P m Z := by
  have ht := Signed.terminal_nonneg hp m hz
  have he := errors_nonneg hp m
  have hr := remainder_nonneg n P.d
  have hb := hw.trans hw'
  calc
    _ ≤ w * ((n:ℝ)^(4*P.d) * terminal P m Z) * errors P m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (scale_le hp hj (Nat.cast_le.2 hdn) hn hz _) hw) he
    _ = w * ((n:ℝ)^(4*P.d) * errors P m) * terminal P m Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hw'
      (errors_le hp hs hj hρ hd hM (by linarith)) (by positivity) hb) ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end
