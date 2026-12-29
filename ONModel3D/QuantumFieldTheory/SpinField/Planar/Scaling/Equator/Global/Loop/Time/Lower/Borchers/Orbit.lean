module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Sample
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! Products of nearby translates give arbitrarily many exact zeros of the mixed coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Borchers

open Set Filter Metric
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {Ω : H} {P Z : H →L[ℂ] H} {δ u t : ℝ}

def translate (V : Flow (Motion H)) (t : ℝ) := (V t).conjStarAlgEquiv

theorem translate_zero (V : Flow (Motion H)) (Z : H →L[ℂ] H) :
    translate V 0 Z = Z := by
  rw [translate,V.zero]
  rfl

theorem translate_add (V : Flow (Motion H)) (t u : ℝ) (Z : H →L[ℂ] H) :
    translate V t (translate V u Z) = translate V (t+u) Z := by
  rw [translate,translate,translate,V.add]
  rfl

def tower (V : Flow (Motion H)) (Z : H →L[ℂ] H) (u : ℝ) : ℕ → H →L[ℂ] H
  | 0 => 1
  | n+1 => translate V (-((n : ℝ)*u)) Z * tower V Z u n

theorem tower_norm (V : Flow (Motion H)) (hZ : ‖Z‖ ≤ 1) (u : ℝ) (n : ℕ) :
    ‖tower V Z u n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [tower]
    apply (norm_mul_le _ _).trans
    rw [StarAlgEquiv.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans hZ

theorem tower_zero (V : Flow (Motion H)) (hZ : Z*Z = Z) (n : ℕ) :
    tower V Z 0 (n+1) = Z := by
  induction n with
  | zero => simp [tower,translate_zero]
  | succ n ih => rw [tower,ih,mul_zero,neg_zero,translate_zero,hZ]

include ha in
theorem tower_continuous (Z : H →L[ℂ] H) (n : ℕ) (x : H) :
    Continuous (fun u => tower V Z u n x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let f := fun u : ℝ => (n:ℝ)*u
    have hf : Continuous f := by unfold f; fun_prop
    have hh := (Transverse.joint ha ih).comp (continuous_id.prodMk hf)
    have hu : Continuous (fun u => Z (V (f u) (tower V Z u n x))) := Z.continuous.comp hh
    have hw := (Transverse.joint ha hu).comp (continuous_id.prodMk hf.neg)
    simp only [id_eq,Pi.neg_apply] at hw
    have he (u : ℝ) : (V (-f u)).symm = V (f u) := by rw [V.neg]; rfl
    change Continuous (fun u => V (-f u) (Z ((V (-f u)).symm (tower V Z u n x))))
    simp only [he]
    exact hw

theorem tower_commute (hc : ∀ s : ℝ, |s| < 2*δ → Commute P (translate V s Z))
    (ht : |t| < δ) (n : ℕ) (hu : ∀ i : ℕ, i < n → |(i:ℝ)*u| ≤ δ/8) :
    Commute P (translate V t (tower V Z u n)) := by
  induction n with
  | zero =>
    rw [tower,map_one]
    exact Commute.one_right _
  | succ n ih =>
    rw [tower,map_mul,translate_add]
    refine (hc _ ?_).mul_right (ih fun i hi => hu i (hi.trans n.lt_succ_self))
    rw [← sub_eq_add_neg]
    linarith only [abs_sub t (n*u),ht,hu n n.lt_succ_self,abs_nonneg t]

theorem tower_zeros (hδ : 0 < δ) (hc : ∀ s : ℝ, |s| < 2*δ → Commute P (translate V s Z))
    (hp : P*Z = 0) (n : ℕ) (hu : ∀ i : ℕ, i < n → |(i:ℝ)*u| ≤ δ/8)
    (i : ℕ) (hi : i < n) : P * translate V ((i:ℝ)*u) (tower V Z u n) = 0 := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [tower,map_mul,translate_add,← mul_assoc]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi'
    · rw [add_neg_cancel,translate_zero,hp,zero_mul]
    · have hh := hc (i*u + -((n:ℝ)*u)) (by
        rw [← sub_eq_add_neg]
        linarith only [abs_sub (i*u) (n*u),hu i hi,hu n n.lt_succ_self,hδ])
      rw [hh.eq,mul_assoc,ih (fun j hj => hu j (hj.trans n.lt_succ_self)) hi',mul_zero]

end Borchers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
