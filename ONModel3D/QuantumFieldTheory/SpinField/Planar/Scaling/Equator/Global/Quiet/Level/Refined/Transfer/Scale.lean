module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Prepared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a scale k, square moment control gives a normalized
exterior preparation of error at most twice exp(-k). Its cost for
the relative entropy continuity theorem stays bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

structure Fit (M : VonNeumannAlgebra H) (Ω x : H) (k : ℝ) (Y : H →L[ℂ] H) : Prop where
  remote : Y ∈ M.commutant
  norm : ‖Y‖ ≤ exp (3*k)
  unit : ‖Y Ω‖ = 1
  error : ‖x-Y Ω‖ ≤ 2*exp (-k)

theorem neg_bound (hk : 1 ≤ k) : exp (-k) ≤ 1/2 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le two_pos (by linarith only [hk,add_one_le_exp k])

variable [Nontrivial H]

theorem fit (h : Square M Ω x C) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hC : 0 ≤ C) (hk : 1 ≤ k) (hc : C ≤ k) : ∃ Y, Fit M Ω x k Y := by
  have hs : 2 ≤ exp k := by linarith only [hk,add_one_le_exp k]
  have hl : C ≤ 2*exp (-k)*exp (2*k) := by
    rw [mul_assoc,← exp_add,show -k + 2*k = k by ring]
    linarith only [add_one_le_exp k,hk,hc]
  obtain ⟨Z,hZ,hn,he⟩ := h.prepare hx hΩ (one_le_exp (by linarith only [hk])) (exp_pos _) hl hC
  have hh : 1/2 ≤ ‖Z Ω‖ := by
    linarith only [hx,norm_le_norm_sub_add x (Z Ω),he,neg_bound hk]
  have hp : 0 < ‖Z Ω‖ := by linarith only [hh]
  let z := (‖Z Ω‖:ℂ)⁻¹
  refine ⟨z • Z,M.commutant.toStarSubalgebra.smul_mem hZ _,?_,
    norm_direction (norm_pos_iff.mp hp),?_⟩
  · have hz : ‖z‖ ≤ 2 := by
      rw [show z = (‖Z Ω‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg hp.le,← one_div,div_le_iff₀ hp]
      linarith only [hh]
    rw [norm_smul,show 3*k = k+2*k by ring,exp_add]
    exact mul_le_mul (hz.trans hs) hn (norm_nonneg _) (exp_pos _).le
  exact (Strong.Hinge.direction_error hx (norm_pos_iff.mp hp)).trans
    (mul_le_mul_of_nonneg_left he zero_le_two)

private theorem prepare (h : Square M Ω x C) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hC : 0 ≤ C) (hy : Fit M Ω x k Y) : Prepares M Ω (Y Ω) (7+C) := by
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hu := log_nonneg hn'
  rcases le_total (3*k) (n:ℝ) with ht|ht
  · refine ⟨Y,hy.remote,hy.norm.trans (exp_le_exp.mpr ht),?_⟩
    rw [sub_self,norm_zero]
    positivity
  have hc : C ≤ 2*((C+1)/n)*exp n := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (n:ℝ)) hC,
      add_one_le_exp (n:ℝ),hC,hn',mul_nonneg hC hn₀.le]
  obtain ⟨Z,hZ,hl,he⟩ := h.prepare hx hΩ (one_le_exp hn₀.le)
    (show 0 < (C+1)/(n:ℝ) by positivity) hc hC
  have hh : 2*exp (-k) ≤ 6/n := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hn₀]
    linarith only [ht,add_one_le_exp k]
  refine ⟨Z,hZ,hl,(norm_sub_le_norm_sub_add_norm_sub (Y Ω) x (Z Ω)).trans ?_⟩
  rw [norm_sub_rev (Y Ω) x]
  refine (add_le_add (hy.error.trans hh) he).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hu,mul_nonneg hC hu]) hn₀.le

theorem sequence (h : Square M Ω x C) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hC : 0 ≤ C) (hk : 1 ≤ k) (hc : C ≤ k) :
    ∃ V : ℕ → H →L[ℂ] H, (∀ n : ℕ, Fit M Ω x (k+n) (V n)) ∧
      (∀ n, Prepares M Ω (V n Ω) (7+C)) ∧ Tendsto (fun n => V n Ω) atTop (𝓝 x) := by
  have hu (n : ℕ) : k ≤ k+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  choose V hV using fun n => fit h hΩ hx hC (hk.trans (hu n)) (hc.trans (hu n))
  refine ⟨V,hV,fun n => prepare h hΩ hx hC (hV n),?_⟩
  have ht : Tendsto (fun n : ℕ => exp (-(k+n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_left _ k tendsto_natCast_atTop_atTop))
  have hz : Tendsto (fun n : ℕ => 2*exp (-(k+n))) atTop (𝓝 0) := by simpa using ht.const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) hz)
  rw [norm_sub_rev]
  exact (hV n).error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
