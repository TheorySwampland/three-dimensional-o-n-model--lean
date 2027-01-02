module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Letter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Every shell in a fixed multiple of the logarithmic window uses a permitted calibration. The bound includes the offset of the printed point unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Critical Reference WordJet PowerSeries Filter
open Selection.Path Meet.Resolvent
open Meet (PositiveScale depth window)
open scoped Topology

variable (N : Tuning κ)

def horizon (B : ℝ) (t : ℕ) :=
  B + ((N.soft:ℝ) + |(F.octave F.ends.unit.val:ℝ)|) + (F.long:ℝ)*((t:ℝ)+1)

theorem time_bound {n t : ℕ} {B W : ℝ} (hW : 1 ≤ W) (g : Sphere)
    (hg : |(F.octave g.2.val:ℝ)| ≤ B*W) (hn : (n:ℝ) ≤ ((t:ℝ)+1)*W) :
    |(phase F N (F.sink n g):ℝ)| ≤ horizon F N B t * W := by
  rw [phase_at,phase,horizon]
  push_cast
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add hg le_rfl)) le_rfl)) le_rfl |>.trans ?_)
  rw [Nat.abs_cast,abs_of_nonneg (show 0 ≤ (F.long:ℝ)*n by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) F.long),
    le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N.soft) hW,
    le_mul_of_one_le_right (abs_nonneg (F.octave F.ends.unit.val:ℝ)) hW]

variable {F} {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {v : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem calibrated (hw : PositiveScale l w) (h : Ratio.Calibrated l w mark U o v R p)
    (B : ℝ) (t k M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ g : Sphere, |(F.octave g.2.val:ℝ)| ≤ B*window w s →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≤ depth w t s,
      let a := phase F N (F.sink n g)
      constantCoeff (Ratio.weight F mark U s j x a F.long) ≠ 0 ∧
        ∀ i ≥ k, testNorm k 1 (Ratio.factor o v R p s i x a F.long -
          Ratio.physical F mark U s j x a F.long) ≤ w s^M := by
  filter_upwards [h F.long k M (horizon F N B t)] with D hd
  filter_upwards [hd,hw.large,hw.upper_depth t] with s hs hW ht j g hg x hx n hn
  exact hs _ (time_bound F N hW g hg ((Nat.cast_le.mpr hn).trans ht)) x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
