module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Shadow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Project the actual signed rows to any smaller radius and pay for that radius alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}

open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop from_jet)

variable {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {z : Letters Λ} (hz : ∀ S x, 0 < entries z S x)
    {s n a r : ℕ} (F : ℕ → Reverse.Row Λ s) (hn : n ≤ s)

def rows :=
  shadow (table z hz (box n)) (extract hn) (Advance.value (Update.average hz s) F)

theorem rows_read (g : Word Λ n → Direction) :
    reading (table z hz (box n)) (rows hz F hn) g =
      Advance.weighted (Update.average hz s) F (crop hn g) :=
  shadow_read _ _ _ _

theorem rows_measures (hr : 0 < r) (hb : 1 ≤ B)
    (hf : ∀ j < k, Reverse.Cost z r a B (F j)) :
    Measures (table z hz (box n)) k r (((k:ℝ)+1)^2*B*(1+n)^a) (rows hz F hn) := by
  intro D g hg
  have hd := hg.1
  have hb' := zero_le_one.trans hb
  rw [rows_read]
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine (sum_le_card_nsmul _ _ (((k:ℝ)+1)*(B*(1+n)^a*D)) ?_).trans_eq ?_
  · intro j hj
    have hj' := mem_range_succ_iff.mp hj
    have h := Advance.read_envelope hz hr hb (k := j)
      (fun i hi => hf i (hi.trans_le hj')) hn ((from_jet hz hr hg).mono hj' le_rfl le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hj') _) (by positivity))
  simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
