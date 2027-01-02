module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Timer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Tone
import Mathlib.Tactic.Positivity

/-! For a word and its rotated copy, the signed substitution is identical
at every degree. A nonempty word is charged at its own normalized tone.
The empty word is fixed exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open PowerSeries Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open Flow.Mark.Orbit (polarity)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Flow.Family} {t : F.Tone} {i n : ℕ}
open WordJet (Direction)

def PerWord (F : Frame κ) (k : ℕ) (A E : ℝ) (Y : Flow.Family → Direction)
    (v : Flow.Family) : Prop :=
  ∀ i ≤ k, |coeff i (Y v)| ≤ F.fee v * A ∧ ∀ a : Group3,
    |twist a (fun u => coeff i (Y u)) v - coeff i (Y v)| ≤ F.fee v * E

variable (o : F.Tables) (u : Wide) (l s : ℕ)
    (R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    {k L : ℕ} {A E : ℝ}

theorem empty (h : v.1 = 0) (hA : 1 ≤ A) (hE : 0 ≤ E) (x : X) :
    PerWord F k A E (words o u l (Lag.Clock.sample R p s n) x) v := by
  have hp (a : Group3) : polarity a.2 v = 1 := by
    have : IsEmpty (Fin v.1) := by rw [h]; exact Fin.isEmpty'
    exact prod_of_isEmpty _
  have he := fee_empty F h
  intro i _
  rw [words_empty _ _ _ _ _ h]
  constructor
  · rw [coeff_C]
    split
    · rw [abs_one]
      exact one_le_mul_of_one_le_of_one_le he hA
    rw [abs_zero]
    exact (zero_le_one.trans (one_le_mul_of_one_le_of_one_le he hA))
  intro a
  rw [twist,hp,one_mul,words_empty _ _ _ _ _ (show (Cube.family a v).1 = 0 from h),
    sub_self,abs_zero]
  exact mul_nonneg (zero_le_one.trans he) hE

theorem input (hl : Flow.Legal F.protect F.ratio.val v.2) (ht : F.Tuned v)
    (hlen : v.1 ≤ L) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (h : Control F k L A E (Lag.Clock.signed R p (tick F l v) s))
    {x : X} (hx : ‖x‖ ≤ 1) :
    PerWord F k A E (words o u l (Lag.Clock.sample R p s k) x) v := by
  by_cases hv : v.1 = 0
  · exact empty o u l s R p hv hA hE x
  obtain ⟨t,he⟩ := exists_tone hv hl ht
  have hs : t.val.val.1 ≤ L := by rw [he]; exact hlen
  have hu := load_le_fee u he
  have h₀ := Layer.load_pos F u.val t
  intro i hi
  obtain ⟨hc,hd⟩ := h i hi x hx t
  constructor
  · rw [word_coord o u l s R p x hi he,abs_mul,abs_of_pos h₀]
    exact mul_le_mul hu hc (abs_nonneg _) (h₀.le.trans hu)
  intro a
  rw [abs_sub_comm,word_rotation o u l s R p x hi he a,abs_mul,abs_of_pos h₀]
  exact mul_le_mul hu (hd a hs) (abs_nonneg _) (h₀.le.trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
