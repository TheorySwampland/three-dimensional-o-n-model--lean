module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Marginal

/-! Compute both predictions on a common larger box. The observation and prediction radii need no ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open Meet.Reading (project)
open Critical.Cut (box_subset)
variable {R : ℕ} {f : Word A n → ℝ}

theorem table_image (hp : ∀ S x, 0 < entries p S x) (hr : r ≤ R) :
    Image (table p hp (box R)) (table p hp (box r))
      (project (A := A) (box_subset hr)) :=
  Image.of_mean fun g => by rw [table_integral,table_integral]; rfl

set_option maxHeartbeats 800000 in
theorem reading_poster (hp : ∀ S x, 0 < entries p S x) (hr : r ≤ R) (V : Hilbert p) :
    reading hp r V = poster (table p hp (box R)) (table p hp (box r))
      (project (box_subset hr)) (reading hp R V) := by
  funext y
  rw [poster,eq_div_iff ((table p hp (box r)).positive y).ne',mul_comm]
  refine ((Hilbert.sample p hp).marginal (box_subset hr) y V).symm.trans ?_
  unfold Meet.Prefix.collect
  refine sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [mem_filter]

theorem reading_expand (hp : ∀ S x, 0 < entries p S x) (hn : n ≤ R) (hr : r ≤ R)
    (f : Word A n → ℝ) :
    reading hp r ((Hilbert.tests p).expand (box n) f) =
      poster (table p hp (box R)) (table p hp (box r))
        (project (box_subset hr)) (f ∘ project (box_subset hn)) := by
  rw [reading_poster hp hr]
  have h : reading hp R ((Hilbert.tests p).expand (box n) f) =
      f ∘ project (box_subset hn) :=
    funext ((Hilbert.sample p hp).average_expand (box_subset hn) f)
  rw [h]

theorem reading_bound (hp : ∀ S x, 0 < entries p S x) (hf : ∀ y, |f y| ≤ B)
    (r : ℕ) (y : Word A r) :
    |reading hp r ((Hilbert.tests p).expand (box n) f) y| ≤ B := by
  rw [reading_expand hp (le_max_left n r) (le_max_right n r)]
  exact (table_image hp (le_max_right n r)).bound (fun _ => hf _) y

theorem Near.read (h : Near (table p hp (box R)) (table q hq (box R)) (ε^k))
    (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B)
    (hn : n ≤ R) (hr : r ≤ R) :
    Moment (table p hp (box r)) k (2*B*ε)
      (fun y => reading hp r ((Hilbert.tests p).expand (box n) f) y -
        reading hq r ((Hilbert.tests q).expand (box n) f) y) := by
  simp only [reading_expand hp hn hr,reading_expand hq hn hr]
  exact h.posterior hk he hB (fun x => hf (project (box_subset hn) x))
    (table_image hp hr) (table_image hq hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
