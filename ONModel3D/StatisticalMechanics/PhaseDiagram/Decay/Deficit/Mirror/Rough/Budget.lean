module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Side

/-! Volume and position cost on an entire component, deficit-mirror.md, L7.1 and L7.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

open Box (extras envelope shifted grid height span budget)

theorem Scales.grid (hs : Scales g W R s) (A : Layout B f) (a : Tag f n) :
    (#(grid (height A R W a) (span R W)):ℝ) ≤
      196 * (R/W:ℝ)^2 * if a ∈ A.except n then (R/W:ℝ) else 1 := by
  have hx := hs.ratio
  have he : ((height A R W a:ℝ)+1) ≤ 4 * if a ∈ A.except n then (R/W:ℝ) else 1 := by
    unfold height
    split
    · linarith [Box.span_bound hs.w_one hs.le]
    · norm_num
  refine (Box.grid_bound hs.w_one hs.le _).trans
    ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_)
  ring

def cost (b : ℝ) : ℝ := 1 + 27 * ((2+b)*b) + 729 * b^5

theorem cost_one (hb : 0 ≤ b) : 1 ≤ cost b :=
  le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem Scales.extra (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (r : Fin n → Fin B) (a : Tag f n) :
    (∑ y ∈ extras A K a, envelope A b r a y) *
      (if a ∈ shifted f n then Mixed.volume W else 1) ≤ cost b * (R/W:ℝ)^(3*s+6*ε) := by
  have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
  have hx := hs.ratio
  have hs₀ := hs.nonneg
  cases a with
  | inl e =>
    rw [ite_eq_right Box.not_mem_shifted, mul_one]
    refine (Box.fine_total h r e).trans (le_trans ?_ (le_mul_of_one_le_right
      (zero_le_one.trans (cost_one hb)) (Real.one_le_rpow hx (by positivity))))
    exact le_add_of_nonneg_right (by positivity)
  | inr e =>
    rw [ite_eq_left Box.mem_shifted]
    refine (mul_le_mul_of_nonneg_right (Box.coarse_total h r e) (Box.volume_nonneg W)).trans
      ((hs.coarse h he (r e)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem Scales.budget (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (r : Fin n → Fin B) (a : Tag f n) :
    budget A K R W b r a ≤ (196 * cost b * (R/W:ℝ)^(2+3*s+6*ε)) *
      if a ∈ A.except n then (R/W:ℝ) else 1 := by
  have hx := zero_lt_one.trans_le hs.ratio
  have hb : 0 ≤ b := zero_le_one.trans h.shift.one_le
  have hc := cost_one hb
  unfold Box.budget
  refine (mul_le_mul (hs.grid A a) (hs.extra h he r a)
    (mul_nonneg (sum_nonneg fun _ _ => Box.envelope_nonneg A hb r _ _)
      (by split; exact Box.volume_nonneg W; exact zero_le_one)) (by split <;> positivity)).trans_eq ?_
  rw [add_assoc (2:ℝ), Real.rpow_add hx 2, Real.rpow_two]
  ring

theorem Scales.product (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (r : Fin n → Fin B) (D : Finset (Tag f n)) :
    ∏ a ∈ D, Box.budget A K R W b r a ≤ (196 * cost b * (R/W:ℝ)^(2+3*s+6*ε))^#D *
      (R/W:ℝ)^#(D ∩ A.except n) := by
  rw [← prod_const, ← Box.marked_prod, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun a _ => Box.budget_nonneg h r a) fun a _ => hs.budget h he r a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
