module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vacuum preparations for the upper-left vector lift to preparations
for the amplified family, uniformly as the off-diagonal entries tend
to zero. A fixed shift of the norm budget absorbs the other entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Level.Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}
open Real (exp log)
open ContinuousLinearMap

theorem shifted (hx : ‖x‖ = 1) (h : ∀ k : ℕ, 1 ≤ k → ∃ Y ∈ M.commutant, ‖Y‖ ≤ 16 * exp k ∧
    ‖x - Y Ω‖ ≤ a * (1+log k)/k) : Prepares M Ω x (8 + 2*|a|) := by
  intro k hk
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hl := Real.log_nonneg hk₁
  by_cases he : k < 8
  · refine ⟨0,zero_mem _,by rw [norm_zero]; exact (Real.exp_pos _).le,?_⟩
    rw [zero_apply,sub_zero,hx,le_div_iff₀ hk₀,one_mul]
    have hi : (k:ℝ) < 8 := by exact_mod_cast he
    have hm : (k:ℝ) ≤ 8 + 2 * |a| := hi.le.trans (le_add_of_nonneg_right (by positivity))
    exact hm.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl))
  let j := k-4
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hj₁
  have heq : (k:ℝ) = 4 + (j:ℝ) := by exact_mod_cast (show k = 4+j by dsimp [j]; omega)
  have hjk : (k:ℝ) ≤ 2 * j := by exact_mod_cast (show k ≤ 2*j by dsimp [j]; omega)
  obtain ⟨Y,hY,hn,h₁⟩ := h j hj
  refine ⟨Y,hY,hn.trans ?_,h₁.trans ?_⟩
  · have hh : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hp : (16:ℝ) ≤ exp 4 := by
      have hu := pow_le_pow_left₀ zero_le_two hh 4
      rw [← Real.exp_natCast_mul] at hu
      norm_num at hu
      exact hu
    rw [heq,Real.exp_add]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  · rw [div_le_div_iff₀ hj₀ hk₀]
    have hm := Real.log_le_log hj₀ (show (j:ℝ) ≤ k by linarith only [heq])
    have hu := Real.log_nonneg hj₁
    calc
      _ ≤ |a| * (1+log k) * (2*j) := mul_le_mul
        (mul_le_mul (le_abs_self _) (add_le_add le_rfl hm) (by positivity) (abs_nonneg _))
        hjk hk₀.le (by positivity)
      _ = 2*|a| * (1+log k) * j := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by norm_num)

theorem right_norm (X : H →L[ℂ] H) (i j : Fin 2) :
    ‖S.right i j X‖ ≤ 2 * ‖X‖ := by
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have hi (k : Fin 2) : ‖S.put k i (X (adjoint (S.put k j) z))‖ ≤ ‖X‖ * ‖z‖ := by
    rw [S.put_norm]
    exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.take_norm k j z) (norm_nonneg _))
  rw [Relative.Slot.right,Fin.sum_univ_two,add_apply,comp_apply,comp_apply,comp_apply,comp_apply,
    mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hi 0) (hi 1))

theorem exchange_norm : ‖exchange S‖ ≤ 4 := by
  have hi (i j : Fin 2) : ‖S.right i j 1‖ ≤ 2 := by
    refine (right_norm S _ i j).trans ?_
    exact mul_le_of_le_one_right zero_le_two
      (opNorm_le_bound _ zero_le_one (fun z => by rw [one_apply_eq_self,one_mul]))
  exact (norm_add_le _ _).trans ((add_le_add (hi 0 1) (hi 1 0)).trans (by norm_num))

def lift (Y : H →L[ℂ] H) (s : ℝ) :=
  ((scale s / unit : ℝ) : ℂ) • (S.right 0 0 Y + (s:ℂ) • exchange S)

theorem lift_mem (s : ℝ) {Y : H →L[ℂ] H} (hY : Y ∈ M.commutant) :
    lift S Y s ∈ (S.rows M).commutant :=
  (S.rows M).commutant.toStarSubalgebra.smul_mem (add_mem
    (S.right_mem hY 0 0) ((S.rows M).commutant.toStarSubalgebra.smul_mem (exchange_mem S M) _)) _

theorem lift_norm (hs : s ∈ Ioc (0:ℝ) 1) {Y : H →L[ℂ] H} {k : ℕ}
    (hn : ‖Y‖ ≤ exp k) : ‖lift S Y s‖ ≤ 16 * exp k := by
  have hu : scale s / unit ≤ 2 := by
    rw [unit,div_inv_eq_mul]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (scale_le _)).trans
      (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩)
  have hx : ‖(s:ℂ) • exchange S‖ ≤ 4 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (exchange_norm S)
  rw [lift,norm_smul,Complex.norm_real,Real.norm_of_nonneg (div_pos (scale_pos _) unit_pos).le]
  refine (mul_le_mul hu (norm_add_le _ _) (norm_nonneg _) zero_le_two).trans ?_
  linarith only [right_norm S Y 0 0,hn,hx,Real.one_le_exp_iff.mpr k.cast_nonneg]

theorem lift_apply (Y : H →L[ℂ] H) (s : ℝ) (Ω : H) :
    lift S Y s (reference S Ω) = sample S (Y Ω) Ω s := by
  rw [lift,reference,smul_apply,Complex.coe_smul,ContinuousLinearMap.map_smul_of_tower,
    smul_smul,div_mul_cancel₀ _ unit_pos.ne',add_apply,S.right_pair,smul_apply,Complex.coe_smul,
    exchange_pair]
  rfl

theorem prepares (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Prepares M Ω x a)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    Prepares (S.rows M) (reference S Ω) (sample S x Ω s) (8 + 2*|a|) := by
  refine shifted (sample_norm S hx hΩ s) fun k hk => ?_
  obtain ⟨Y,hY,hn,h₁⟩ := h k hk
  refine ⟨_,lift_mem S s hY,lift_norm S hs hn,?_⟩
  rw [lift_apply,sample,sample,← smul_sub,mixed,mixed,add_sub_add_right_eq_sub,← map_sub,
    norm_smul,S.put_norm,Real.norm_of_nonneg (scale_pos s).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (scale_le _)).trans h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
