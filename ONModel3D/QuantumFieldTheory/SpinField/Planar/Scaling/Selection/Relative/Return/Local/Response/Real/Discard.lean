module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-! A single letter with zero readings through T is negligible at
separated integer sites after any normalization of order less than T. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest average)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Module MvPowerSeries Finset Filter MeasureTheory
open LocalTest (regular blend)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

open Band.Path (pathRate amount)

theorem weighted_decay {m k : ℕ} (hb : 1 < (width m:ℝ)) (hT : (k:ℝ) < T) (N : ℕ) :
    Tendsto (fun n => ((width m:ℝ)^n)^k * pathRate m T N n) atTop (𝓝 0) := by
  let c := (width m:ℝ)
  have hc : 0 < c := zero_lt_one.trans hb
  let ρ := c^k * c^(-T)
  have hρ : 0 < ρ := mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos hc _)
  have hρ' : ρ < 1 := by
    rw [show ρ = c^k * c^(-T) from rfl,← Real.rpow_natCast,← Real.rpow_add hc]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one N hρ.le hρ').comp
    (tendsto_add_atTop_nat 1)).mul_const ρ⁻¹
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply,pow_succ ρ,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc,
    mul_inv_cancel₀ hρ.ne',mul_one,pathRate,pow_right_comm (width m:ℝ) n k]
  dsimp only [ρ,c]
  rw [mul_pow,mul_left_comm]

theorem integer_gap {x y : Site} (h : x ≠ y) : 1 ≤ ‖x-y‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
  refine le_trans ?_ (norm_le_pi_norm (x-y) i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (show (x-y) i ≠ 0 from hi)

theorem dilated_gap {x : Fin q → Site} (hx : Function.Injective x)
    (n : ℕ) (i j : Fin q) (hij : i ≠ j) :
    (width m:ℝ)^n ≤ ‖(width m)^n • x i - (width m)^n • x j‖ := by
  rw [← smul_sub,norm_site_smul (pow_pos (width_pos m) n),Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity) (integer_gap (hx.ne hij))

include a M in
theorem discard_high (h : Smooth.Available s) (V : Band.Spectrum s T)
    {k : ℕ} (hT : (k:ℝ) < T) (F : Fin q → regular v.fixed)
    {x : Fin q → Site} (hx : Function.Injective x) (i : Fin q)
    (hi : Band.readings v T (F i) = 0) :
    Tendsto (fun n => (b^n)^k * letterIntegral v F (fun j => (width m)^n • x j))
      atTop (𝓝 0) := by
  let γ : Fin q → ℝ := fun j => if j = i then T else 0
  let f : Fin q → Test := fun j => if j = i then V.high (embed (F j)) else embed (F j)
  have hγ (j) : γ j ≤ T := by
    unfold γ
    split
    · exact le_rfl
    · exact (Nat.cast_nonneg _).trans hT.le
  have hf (j) : V.Above a M (γ j) (f j) := by
    by_cases hj : j = i
    · rw [show f j = V.high (embed (F j)) from ite_eq_left hj]
      exact V.above_high a M _ _
    intro e he l
    have h₀ := (Band.level_range (Band.level_mem l)).1
    rw [show γ j = 0 from ite_eq_right hj] at he
    exact (he.not_ge h₀).elim
  have h₀ : (fun j => term 0 (f j)) = F := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [show f i = V.high (embed (F i)) from ite_eq_left rfl,V.high_apply,map_sub,V.low_initial,
        initial,V.ordinary_zero hi,sub_zero]
    rw [show f j = embed (F j) from ite_eq_right hj,initial]
  let K := ∑ j, ‖x j‖
  let L : Dual ℝ B := (residue a.drift M a.experiment.zero).toLinearMap
  obtain ⟨N,l,p,_,H,_,h₁⟩ := Product.separated a M V h.1 hγ L K
  have h₂ := ((weighted_decay (m := m) (one_lt_two.trans v.wide) hT N).const_mul H).mul_const
    (∏ j, amount v M l p (f j))
  rw [mul_zero,zero_mul] at h₂
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₂)
  have hbound (j) : ‖(width m)^n • x j‖ ≤ K*b^n := by
    rw [norm_site_smul (pow_pos (width_pos m) n),Nat.cast_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) (mem_univ j)) (by positivity)
  have hh := h₁ n _ f hbound (dilated_gap hx n) hf
  have hs : ∑ j, γ j = T := by simp [γ]
  rw [hs,show L (Product.joint a M f (fun j => (width m)^n • x j)) = _ from joint_residue a M _ f,h₀] at hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b^n)^k)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b^n)^k)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
