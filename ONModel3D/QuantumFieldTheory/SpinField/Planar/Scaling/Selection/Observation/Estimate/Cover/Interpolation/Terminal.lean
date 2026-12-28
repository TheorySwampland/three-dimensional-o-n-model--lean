module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Mass
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! The reciprocal integer mesh of the physical velocity and the
exponential mesh of the observation have uniformly comparable
spacings. The cutoffs also leave room for the averaged potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Equator.Peak.Wall (terminal)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Speed (spacing error)
open Contact (width)
open Tail (nodes scale)

variable {a : Spacing} {m : ℕ} {t u h σ ξ : ℝ}

theorem reciprocal (ht : 0 ≤ t) :
    (spacing t).val ≤ (mesh (terminal t)).val ∧
      (mesh (terminal t)).val ≤ 2*(spacing t).val ∧
      (mesh (terminal t)).val ≤ 1 := by
  have hn := Ward.Stream.terminal_pos ht
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have hp : 1 ≤ (terminal t:ℝ) := Nat.one_le_cast.mpr hn
  have hs : (spacing t).val = (Real.exp t)⁻¹ := Real.exp_neg _
  rw [mesh_val hn,hs]
  refine ⟨?_,?_,inv_le_one_of_one_le₀ hp⟩
  · exact inv_anti₀ (zero_lt_one.trans_le hp) (Nat.floor_le (Real.exp_pos t).le)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀
    (zero_lt_one.trans_le hp) (Real.exp_pos _)]
  linarith only [show Real.exp t/2 < terminal t from Nat.div_two_lt_floor he]

theorem horizon_large (s : Sizes a u h m) : 128 ≤ horizon a u := by
  have := s.cells
  have := s.word_room
  have := s.outer
  omega

theorem word_room (s : Sizes a u h m) : 32*m ≤ wordRadius a h := by
  apply Nat.le_floor
  rw [le_div_iff₀' a.property]
  have hr := s.room
  push_cast at hr ⊢
  linarith only [hr,s.fixed,s.positive,show 0 < a.val from a.property]

theorem pair_room {x : Fin 2 → Site} (s : Sizes a u h m) (hu : u ≤ 1/2048)
    (hd : u/4 < a.val * dist (x 1) (x 0)) : 32*m ≤ pairRadius a h x := by
  refine le_min (word_room s) (Nat.le_floor ?_)
  apply le_of_mul_le_mul_left _ a.property
  push_cast
  linarith only [hd,s.high,mul_le_mul_of_nonneg_right hu s.positive.le,s.positive]

theorem eventually_room (ν : Law) (p : RealTest) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hh : 0 < h) (hunit : h ≤ 1) :
    ∀ᶠ t in atTop,
      let a := spacing t
      let m := width ξ (2*σ) t
      32*m ≤ wordRadius a h ∧
        ∀ x ∈ nodes ν a (scale ξ σ t) p (width ξ σ t), 32*m ≤ pairRadius a h x := by
  filter_upwards [eventually_sizes hξ hξ₁ hσ hh hunit,
    (Contact.tendsto_power hξ hσ).eventually_lt_const (by norm_num : (0:ℝ) < 1/2048),
    eventually_pairs ν p hξ hξ₁ hσ] with t hs hu hp
  exact ⟨word_room hs,fun x hx => pair_room hs hu.le (hp x hx).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
