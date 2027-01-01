module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial

/-! Compute the actual price of each placed assignment before extending it to the full set of letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}

def wordSlope (t : ℝ) (i : Site) (w : A) := (T.u i w t).re / t

def wordCharge (v : Site → A → ℝ) (Y : Finset Site) (w : ↥Y → A) :=
  ∏ i : ↥Y, v i.val (w i)

omit [Fintype A] in
theorem fill_charge (hy : Y ⊆ T.zone) (w : ↥Y → A) (t : ℝ) :
    termPrice T 1 t Y (fillWord T Y w) = wordCharge (wordSlope T t) Y w := by
  rw [termPrice,Pi.one_apply,one_mul,← prod_attach Y]
  refine prod_congr rfl fun i _ => ?_
  have hi := hy i.property
  have hw : fillWord T Y w ⟨i.val,hi⟩ = w i := by
    change Translation.complete Y w i.val = _
    rw [Translation.complete,dite_eq_left i.property]
  simp only [direction,Translation.Vacuum.initial,dite_eq_left hi,hw,wordSlope]

omit [Fintype A] [Nonempty A] in
theorem wordSlope_bound {δ D : ℝ} (hd : T.Disk δ D) (ht : |t| < δ) (i : Site) (w : A) :
    |wordSlope T t i w| ≤ D := by
  by_cases hz : t = 0
  · simpa [wordSlope,hz] using hd.price
  rw [wordSlope,abs_div,div_le_iff₀ (abs_pos.mpr hz)]
  exact (Complex.abs_re_le_norm _).trans
    (by simpa using hd.bound i w (t:ℂ) (by simpa using ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
