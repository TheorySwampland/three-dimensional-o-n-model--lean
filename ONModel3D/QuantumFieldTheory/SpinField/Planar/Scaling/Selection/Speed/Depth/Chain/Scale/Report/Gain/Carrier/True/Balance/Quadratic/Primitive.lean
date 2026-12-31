module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! Transfer a finite residual without fixing its additive constant.
Finite shifts of trimmed primitives agree in every homogeneous law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Slim lo)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}

theorem expand_scalar_sub (p : Letters A) (F : Word A N → ℝ) (a : ℝ) :
    (Hilbert.tests p).expand (box N) (fun x => F x - a) =
      (Hilbert.tests p).expand (box N) F - a • (Hilbert.tests p).one := by
  simp only [sub_eq_add_neg,expand_offset,neg_smul]

theorem Parcel.offset (h : Parcel P (table p hp (box N)) (table q hq (box N)) k n)
    (hk : 0 < k) {F : Word A N → ℝ} (hb : ∀ x, |F x| ≤ P.H^i)
    (hx : NormLE p k (P.err i)
      ((Hilbert.tests p).expand (box N) F - c • (Hilbert.tests p).one)) :
    NormLE q k (P.err (i+2+n+1))
      ((Hilbert.tests q).expand (box N) F - c • (Hilbert.tests q).one) := by
  rw [← expand_scalar_sub] at hx ⊢
  have hm := hx.word hk hp
  have ht := ((Moment.uniform _ k (P.pow_pos _).le hb).sub hm hk).bound
  simp only [sub_sub_cancel,Law.mean_const] at ht
  have he := P.err_nonneg i
  have hu := P.pow_pos i
  have hc : |c| ≤ P.H^(i+1) := by
    refine ((pow_le_pow_iff_left₀ (abs_nonneg c) (mul_nonneg zero_le_two (add_nonneg hu.le he)) hk.ne').mp ht).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (P.err_le i)) zero_le_two) ?_
    rw [← two_mul,← mul_assoc]
    exact P.increase (by norm_num) _
  have hf (x : Word A N) : |F x-c| ≤ P.H^(i+2) :=
    (P.abs_sub (hb x) hc).trans (P.pow_mono (by omega))
  exact ((h.apply hm hk hf).relax (by omega)).expand hk

variable {B : ↥(box 1) → ∀ r, Word A r → ℝ}

def flowWord (P : Precision) (s N : ℕ) (B : ↥(box 1) → ∀ r, Word A r → ℝ) :=
  ∑ u, (placed (trimmed P (B u) s) N u.val - placed (trimmed P (B u) s) N 0)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem flowWord_bound (hs : Within P s) (hn : Within P N) (hN : s+1 ≤ N)
    (B : ↥(box 1) → ∀ r, Word A r → ℝ) (x : Word A N) :
    |flowWord P s N B x| ≤ P.H^5 := by
  rw [flowWord,Finset.sum_apply]
  refine P.sum_bound (n := 4) _ ?_ fun u _ => ?_
  · rw [card_univ,Fintype.card_coe]
    exact (hn.lower (by omega : 1 ≤ N)).volume
  rw [Pi.sub_apply]
  exact P.abs_sub (placed_bound (P.pow_pos 3).le (partial_bound P hs.length (B u)) _ _ _)
    (placed_bound (P.pow_pos 3).le (partial_bound P hs.length (B u)) _ _ _)

theorem expand_placed (hh : Homogeneous p) (F : Word A s → ℝ) {u : Site}
    (hu : StatisticalMechanics.move u (box s) ⊆ box N) :
    (Hilbert.tests p).expand (box N) (placed F N u) =
      translate hh u ((Hilbert.tests p).expand (box s) F) := by
  have he : placed F N u = F ∘ crop hu := funext fun _ => by
    simp only [placed,dite_eq_left hu,Function.comp_apply]
  rw [he,expand_crop hh]

theorem expand_center (hh : Homogeneous p) (F : Word A s → ℝ) (hs : s ≤ N) :
    (Hilbert.tests p).expand (box N) (placed F N 0) =
      (Hilbert.tests p).expand (box s) F := by
  have hi : StatisticalMechanics.move 0 (box s) ⊆ box N := by
    rw [Tier.move_zero]
    exact Critical.Cut.box_subset hs
  rw [expand_placed hh F hi,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply]

theorem expand_flowWord (hh : Homogeneous p) (hN : s+1 ≤ N) (P : Precision)
    (B : ↥(box 1) → ∀ r, Word A r → ℝ) :
    (Hilbert.tests p).expand (box N) (flowWord P s N B) =
      flow hh (fun u => (Hilbert.tests p).expand (box s) (trimmed P (B u) s)) := by
  rw [flowWord,← Meet.Correction.expand_apply,map_sum,flow]
  refine sum_congr rfl fun u _ => ?_
  rw [map_sub,Meet.Correction.expand_apply,Meet.Correction.expand_apply,
    expand_center hh _ (by omega),expand_placed hh _ (move_inside u.property (by omega))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
