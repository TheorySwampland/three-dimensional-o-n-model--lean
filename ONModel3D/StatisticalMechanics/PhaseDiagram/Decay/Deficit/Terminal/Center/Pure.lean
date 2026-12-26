module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Price

/-! The signed correction in the first three degrees. Its ordinary factors use
the symmetric-power estimate with a common price for each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset Table.Partition

variable {Ω J V : Type} [DecidableEq J] {E₀ E H F : (Ω → ℝ) → ℝ} {Q : Site → Ω → ℝ}
    {U B : Finset J} {W : Finset Site} {b r : ℕ}

def cost (r : ℕ) : ℝ := 1000 * (r:ℝ)^(0.34:ℝ)

theorem cost_ge (hr : 1 ≤ r) : 2 ≤ cost r := by
  unfold cost
  linarith [Real.one_le_rpow (show (1:ℝ) ≤ r by exact_mod_cast hr) (by norm_num : (0:ℝ) ≤ 0.34)]

theorem operator (hr : 4 ≤ r) {d : ℝ} (hd : 0 ≤ d) :
    (r:ℝ)^(-150:ℝ) ≤ (r:ℝ)^d * (2*(r:ℝ))^(-100:ℝ) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have h₀ : 1 ≤ (r:ℝ)^d := Real.one_le_rpow (by linarith) hd
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h₀)
  rw [show (-150:ℝ) = (1/2+1)*(-100) by norm_num,Real.rpow_mul hr₀.le,
    Real.rpow_add_one hr₀.ne',← Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by linarith)) hr₀.le) (by norm_num)

theorem pure [Fintype V] {Q : V → Ω → ℝ} (hr : 4 ≤ r) (hb : 1 ≤ b) (hb' : b ≤ 3)
    (h : Correction.Ordinary r E₀ E H Q) :
    Pure r b (-(Correction.delta E₀ H Q (fun y => E (Q y)))) (cost r) := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  refine Pure.neg ⟨hb,hb',Correction.delta_symmetric,(r:ℝ)^Correction.limit b,h.bound b hb hb',
    fun h₂ => ?_,?_⟩
  · obtain ⟨a,ha⟩ := h.small b h₂ hb'
    exact ⟨a,ha.mono (operator hr (Correction.limit_range b).1)⟩
  · refine pure_price (z := 0.34) (by omega) hb hb' ?_
    interval_cases b <;> norm_num [Correction.limit]

/-- Difference between the removed blocks of the raw and corrected tables. -/
def adjustment (E₀ E H : (Ω → ℝ) → ℝ) (Q : Site → Ω → ℝ) : Family J Site :=
  (raw E₀ E Q).add (kept (fun n => n ≤ 3) H Q).neg

theorem adjustment_small (hb : #B ≤ 3) :
    adjustment E₀ E H Q B = -(Correction.delta E₀ H Q (fun y => E (Q y))) := by
  funext x
  simp only [adjustment,raw,tuned,Family.add,Family.neg,kept,hb,ite_true,
    Pi.neg_apply,Correction.delta,Fintype.card_coe,Tensor.joint]
  ring

theorem adjustment_high (hb : 4 ≤ #B) : adjustment E₀ E H Q B = Tensor.joint E₀ Q := by
  funext x
  simp only [adjustment,raw,tuned,Family.add,Family.neg,kept,Tensor.joint,
    ite_eq_right (by omega : ¬#B ≤ 3),ite_eq_right (by omega : #B ≠ 1),add_zero,neg_zero]

theorem adjustment_copies (hb : 1 ≤ b) (hb' : b ≤ 3) :
    Copies U (adjustment E₀ E H Q)
      (-(Correction.delta (J := Fin b) E₀ H (fun y : ↥W => Q y.val) (fun y => E (Q y.val)))) := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  intro B _ hc x e
  rw [adjustment_small (hc.trans_le hb')]
  exact congrArg Neg.neg (Correction.delta_equiv (E := E₀) (H := H) (Q := Q)
    (u := fun y => E (Q y)) e (fun a => (x a).val)).symm

theorem jet_mean (hF : LinearOn F Q) (p : ℕ → Prop) [DecidablePred p] :
    jet (J := J) F Q (kept p H Q) = meanTable p H F Q := by
  ext B y
  obtain ⟨x,rfl⟩ := exists_extend y
  rw [jet_extend hF,meanTable_eq p H Q hF]
  refine Series.mul_congr (fun _ _ => rfl) fun A _ => expo_congr fun C _ hc => ?_
  rw [Series.neg_apply,Series.neg_apply,coefficients,kept_eq _ _ _ _ hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
