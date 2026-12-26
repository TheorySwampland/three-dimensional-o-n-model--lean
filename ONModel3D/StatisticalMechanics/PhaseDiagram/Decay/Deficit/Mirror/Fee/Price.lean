module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Error

/-! Numerical price of the signed bound. The dimension exponent on the terminal term counts only actual endpoints. -/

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

def gain (n d : ℕ) (b X : ℝ) := X + 2*b*remainder n d

theorem gain_nonneg (n d : ℕ) (hb : 0 ≤ b) (hx : 0 ≤ X) : 0 ≤ gain n d b X := by
  have := remainder_nonneg n d
  unfold gain
  positivity

theorem coefficient (hn : 2000 ≤ (n:ℝ)) (hd : d ≤ n) (hm : m ≤ n)
    (hb : 0 ≤ b) (hx : 0 ≤ X) :
    Finish.fee (2*d) m (n^3) ((n:ℝ)^6) b X + b * remainder n d ≤
      (n:ℝ)^(10*m) * gain n d b X := by
  have hr := remainder_nonneg n d
  have hu : 1 ≤ (n:ℝ)^(10*m) := one_le_pow₀ (by linarith)
  exact (add_le_add (fee_le hn hd hm hb hx)
    (le_mul_of_one_le_left (mul_nonneg hb hr) hu)).trans_eq (by unfold gain; ring)

theorem price {P : Param} (hp : P.Fits) (hs : P.Small) (hj : Levels P.M P.L P.J)
    (hρ : 1 ≤ P.ρ) (hd : 2*m ≤ P.d) (hM : (P.M:ℝ) = (n:ℝ)^20)
    (hn : 2000 ≤ (n:ℝ)) (hdn : P.d ≤ n) (hz : 0 ≤ Z)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ b) (hx : 0 ≤ X) :
    Finish.fee (2*P.d) m (n^3) ((n:ℝ)^6) b X * terminal P m Z +
      w * scale P m Z * errors P m ≤
        (n:ℝ)^(10*m) * gain n P.d b X * terminal P m Z := by
  have he := relative hp hs hj hρ hd hM (by linarith) hdn hz hw hw'
  refine (add_le_add le_rfl he).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (coefficient hn hdn (by omega) (hw.trans hw') hx)
    (Signed.terminal_nonneg hp _ hz)

theorem record_price (hg : Large ε c a n) (hn : 2000 ≤ (n:ℝ))
    (hp : (choice ε c a n d J L Y ρ).Fits) (hs : (choice ε c a n d J L Y ρ).Small)
    (hj : Levels ((n:ℝ)^20) L J) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 1.0001)
    (hm : 1 ≤ Fintype.card ι) (hd : 2 * Fintype.card ι ≤ d) (hdn : d ≤ n)
    (hl : ∑ B ∈ D, #B ≤ Fintype.card ι) (hz : 0 ≤ Z)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ b) (hx : 0 ≤ X) :
    let P := choice ε c a n d J L Y ρ
    branch (initial D) *
      (Finish.fee (2*d) (Fintype.card ι) (n^3) ((n:ℝ)^6) b X * terminal P (Fintype.card ι) Z +
        w * scale P (Fintype.card ι) Z * errors P (Fintype.card ι)) ≤
      (n:ℝ)^(2493 * Fintype.card ι) * Y^(Fintype.card ι) * Z * gain n d b X := by
  let P := choice ε c a n d J L Y ρ
  let m := Fintype.card ι
  have hM : (P.M:ℝ) = (n:ℝ)^20 := by change ((n^20:ℕ):ℝ) = _; push_cast; rfl
  have hj' : Levels P.M P.L P.J := by rw [hM]; exact hj
  have he := price hp hs hj' hρ hd hM hn hdn hz hw hw' hx
  have hb : (branch (initial D):ℝ) ≤ (n:ℝ)^m :=
    (Cumulant.Model.branch_le hm hl).trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (by omega)) _)
  have hfee := gain_nonneg n d (hw.trans hw') hx
  have hv := Signed.terminal_nonneg hp m hz
  have ht := terminal_le hg hdn hp hj hρ' hz m
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  change (branch (initial D):ℝ) * ((n:ℝ)^(10*m) * gain n d b X * terminal P m Z) ≤ _
  refine (mul_le_mul hb (mul_le_mul_of_nonneg_left ht (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [show 2493 * Fintype.card ι = m + (10*m + 2482*m) by unfold m; ring, pow_add, pow_add]
  unfold m
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end
