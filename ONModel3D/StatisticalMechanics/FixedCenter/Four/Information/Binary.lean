module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Binary

/-! A single binary probe. Its entropy cost is quadratic in the signal strength
and in the improvement in prediction. See center/probe.md, section 记录. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

open Moderate.Record

def direction (b : Bool) : ℝ := if b then 1 else -1

def chance (m : ℝ) (b : Bool) : ℝ := (1 + direction b * m) / 2

theorem chance_sum (m : ℝ) : ∑ b, chance m b = 1 := by
  rw [Fintype.sum_bool]
  simp only [chance, direction, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem chance_ge {m : ℝ} (hm : |m| ≤ 1 / 2) (b : Bool) : 1 / 4 ≤ chance m b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  cases b <;> simp only [chance, direction, ite_true, Bool.false_eq_true, ite_false] <;> linarith

theorem sign_mean (m : ℝ) : ∑ b, chance m b * direction b = m := by
  rw [Fintype.sum_bool]
  simp only [chance, direction, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem chance_exp {m : ℝ} (hm : |m| ≤ 1 / 2) (v : ℝ) :
    ∑ b, chance m b * Real.exp (v * direction b) ≤ Real.exp (v * m + v ^ 2) := by
  refine le_trans ?_ (two_point_le (m := m) (by linarith) v)
  rw [Fintype.sum_bool, Real.cosh_eq, Real.sinh_eq]
  simp only [chance, direction, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg_one]
  exact le_of_eq (by ring)

theorem entropy_chance {m n : ℝ} (hm : |m| ≤ 1 / 2) (hn : |n| ≤ 1 / 2) :
    ∑ b, chance m b * Real.log (chance m b / chance n b) ≤ 2 * (m - n) ^ 2 := by
  have step (b : Bool) :
      chance m b * Real.log (chance m b / chance n b) ≤
        (1 / 4 : ℝ)⁻¹ * (chance m b - chance n b) ^ 2 + (chance m b - chance n b) := by
    have hp : 0 < chance m b := lt_of_lt_of_le (by norm_num) (chance_ge hm b)
    have hq : 0 < chance n b := lt_of_lt_of_le (by norm_num) (chance_ge hn b)
    exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le).trans
      (chi_le (by norm_num) (chance_ge hn b))
  rw [Fintype.sum_bool]
  refine (add_le_add (step true) (step false)).trans_eq ?_
  simp only [chance, direction, ite_true, Bool.false_eq_true, ite_false]
  ring

variable {Ω : Type} [TopologicalSpace Ω] (ν E : Expectation Ω) (F : Ω → ℝ)

def centered (x : Ω) : ℝ := F x - ν F

theorem continuous_centered (hF : Continuous F) : Continuous (centered ν F) :=
  hF.sub continuous_const

theorem centered_eq (hF : Continuous F) : E (centered ν F) = E F - ν F := by
  unfold centered
  rw [E.sub hF continuous_const, E.const]

variable {F : Ω → ℝ} {l : ℝ} (hF : Continuous F) (hl : ∀ x, |l * F x| ≤ 1 / 2)

theorem abs_scaled (h : ∀ x, |l * F x| ≤ 1 / 2) (hc : Continuous F) : |l * E F| ≤ 1 / 2 := by
  rw [← E.mul l hc]
  exact E.abs_le (hc.const_mul _) h

def column : Channel Ω Bool where
  prob b x := chance (l * F x) b
  cont _ := (continuous_const.add (continuous_const.mul (hF.const_mul _))).div_const _
  pos b x := lt_of_lt_of_le (by norm_num) (chance_ge (hl x) b)
  total x := chance_sum _
  ref b := chance (l * ν F) b
  ref_pos b := lt_of_lt_of_le (by norm_num) (chance_ge (abs_scaled ν hl hF) b)
  ref_sum := chance_sum _

theorem column_mass (b : Bool) :
    (column ν hF hl).mass E b = chance (l * E F) b := by
  have he (m : ℝ) : chance (l * m) b = 1 / 2 + (direction b * l / 2) * m := by
    unfold chance
    ring
  change E (fun x => chance (l * F x) b) = _
  simp only [he]
  rw [E.add continuous_const (hF.const_mul _), E.const, E.mul _ hF]

theorem column_entropy : (column ν hF hl).entropy E ≤ 2 * l ^ 2 * (E (centered ν F)) ^ 2 := by
  simp only [Channel.entropy, column_mass, centered_eq ν E F hF]
  refine (entropy_chance (abs_scaled E hl hF) (abs_scaled ν hl hF)).trans_eq ?_
  ring

theorem tensor_column_entropy {κ : Type} [Fintype κ] (C : Channel Ω κ) :
    ((column ν hF hl).tensor C).entropy E ≤ C.entropy E +
      2 * l ^ 2 * ((column ν hF hl).tensor C).gain E (centered ν F) := by
  rw [Channel.entropy_comm, Channel.tensor_entropy, Channel.gain_comm]
  refine add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_left (C.gain_tensor_le _ E (continuous_centered ν F hF))
      (by positivity : 0 ≤ 2 * l ^ 2)))
  unfold Channel.gain
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (column_entropy ν _ hF hl) (C.mass_pos E i).le).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
