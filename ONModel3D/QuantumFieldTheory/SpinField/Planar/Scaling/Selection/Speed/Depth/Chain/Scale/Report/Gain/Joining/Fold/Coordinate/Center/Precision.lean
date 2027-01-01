module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Spend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the common moment order before paying for the contraction and interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

theorem simultaneous (h : ∀ n, Native g hκ hq R Y F n)
    (hw : Horizon.Wide g l w J a R S) (B k : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ P : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      ∀ n ≤ k, At hκ hq R Y F (move i s) (panel a (B+1) s) n r (a s^P) := by
  choose r hr ht using fun n => (h n).place hw B
  let m := (range (k+1)).sup r
  have hm (j : ℕ) (hj : j ≤ k) : r j ≤ m := le_sup (mem_range_succ_iff.mpr hj)
  refine ⟨m,(hr k).trans (hm k le_rfl),fun P => ?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun j _ => ht j (P+1)),
    Lattice.absorb hw.active 2 P] with s hs ha i hi n hn
  exact (hs n (mem_range_succ_iff.mpr hn) i hi).weaken
    (lt_of_lt_of_le (by decide) (hr n)) (hm n hn) ha

theorem precision (ha : PositiveScale l a) (k P : ℕ) :
    ∃ p : ℕ, ∀ᶠ s in l, fee k * a s^p ≤ contraction (window a s)^k * a s^P := by
  have hb := Shift.Scale.constant ha (abs_nonneg (fee k))
  obtain ⟨p,hp⟩ := hb.spend ha (2*k+P)
  refine ⟨p,?_⟩
  filter_upwards [hp,ha.pos,ha.large] with s ht hs hl
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hs.le _)).trans (ht.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Lattice.accuracy hs P)
    (pow_nonneg (by unfold contraction; positivity) k))
  unfold contraction
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
