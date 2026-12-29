module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The missing tail of each lower reading pays three full powers
of the outer radius. At energy three the absolute sum suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}
variable {r : ℕ} (s : Setup v r) (u : Fin r → ℝ)

open Annulus.Symmetry (fixedEigen mem_eigen)
open Stress.Insertion.Radial (Lowest)
open NonGaussian (betaChi)
open Meet.Reading.Orbit renaming weight → layerWeight

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

private theorem partial_bound (g : ℕ → ℝ)
    (hs : Summable fun n => layerWeight 3 n * ‖g n‖) (N : ℕ) :
    ((N:ℝ)+1)^3 * ‖∑' n, g (n+(N+1))‖ ≤ ∑' n, layerWeight 3 n * ‖g n‖ := by
  have h₀ n := zero_le_one.trans (Orbit.weight_one 3 n)
  have h₁ : Summable (fun n => ‖g n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (Orbit.weight_one 3 n)) hs
  have h₂ := (summable_nat_add_iff (N+1)).mpr h₁
  have h₃ := (summable_nat_add_iff (N+1)).mpr hs
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h₂) (by positivity)).trans ?_
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum ?_ (h₂.mul_left _) h₃).trans ?_
  · intro n
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold layerWeight
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  rw [← hs.sum_add_tsum_nat_add (N+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => mul_nonneg (h₀ n) (norm_nonneg _))

theorem entry (a : Observation v d w) (hw : Lowest w) (hd : 0 ≤ d) :
    ∃ C ≥ (0:ℝ), ∀ (N : ℕ) (f : (↥(box N) → A) → ℝ),
      (∑ n ∈ Finset.range (N+1), (piece (s.potential u) n).val) =
        (Hilbert.tests v.q).expand (box N) f →
      ((N:ℝ)+1)^3 * |⟪(v.cylinder f).read v.system,w⟫| ≤ C := by
  let g (n : ℕ) := a.read (piece (s.potential u) n)
  have hs := a.controlled.piece (s.potential u) 3
  let C := ∑' n, layerWeight 3 n * ‖g n‖
  have h₀ (n) : 0 ≤ layerWeight 3 n * ‖g n‖ :=
    mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)
  refine ⟨C,tsum_nonneg h₀,?_⟩
  intro N f hf
  let x := ∑ n ∈ Finset.range (N+1), piece (s.potential u) n
  have hx : x.val = (Hilbert.tests v.q).expand (box N) f := by
    unfold x
    rw [Submodule.coe_sum]
    exact hf
  have he : ∑ n ∈ Finset.range (N+1), g n =
      (Model.ball N).val^d * ⟪(v.cylinder f).read v.system,w⟫ := by
    rw [← a.local_read hx]
    exact (map_sum a.read _ _).symm
  have ht : Summable (fun n => ‖g n‖) := by
    simpa only [Orbit.weight,pow_zero,one_mul] using a.controlled.piece (s.potential u) 0
  have hsum := ht.of_norm.sum_add_tsum_nat_add (N+1)
  rw [he,(a.controlled.read_sum (s.potential u)).tsum_eq] at hsum
  have hb : (1:ℝ) ≤ (Model.ball N).val := by
    change 1 ≤ 2*((N:ℝ)+1)
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  rcases a.low.eq_or_lt with hd'|hd'
  · subst d
    have hh := (norm_sum_le (Finset.range (N+1)) g).trans
      (ht.sum_le_tsum _ fun _ _ => norm_nonneg _)
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (Model.ball N).property _),
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hh
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show (N:ℝ)+1 ≤ (Model.ball N).val from
        le_mul_of_one_le_left (by positivity) one_le_two) 3) (abs_nonneg _)).trans
      (hh.trans (ht.tsum_le_tsum (fun n => le_mul_of_one_le_left (norm_nonneg _) (Orbit.weight_one ..)) hs))
  rw [s.read_low u a hw hd'] at hsum
  have hm := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
  rw [norm_neg,Real.norm_eq_abs,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (Model.ball N).property _)] at hm
  refine le_trans ?_ (partial_bound g hs N)
  rw [← hm]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow hb hd)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
