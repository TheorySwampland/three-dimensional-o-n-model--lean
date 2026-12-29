module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column

/-! Express the weighted trace of the punctured board as a rectangular column sum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread

open Recovery.Plane
open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active)
open Defect.Cell (board faces)
open scoped Classical

set_option synthInstance.maxSize 1024

theorem rect_sum (d a u c : ℕ+) (b k n : ℕ)
    (w : Matrix (Active d b n) (Active d b n) ℝ)
    (read : (board d a u c false).SpinTable n → (board d a u c false).SpinTable n → ℂ)
    {L m : ℕ} [NeZero m] (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1)))
    {j r s t : ℤ} (hj : j.natAbs < L) (hr : r.natAbs < L) (hs : s.natAbs < L) (ht : t.natAbs < L) :
    Side.blockTrace (board d a u c false) n b k (faces d a u c false b n) w read L j r s t =
      ∑ x : Four (Active d b n × Active d b n), ∑ y : Four (Active d b n × Active d b n),
        ((price w x * price w y : ℝ) : ℂ) *
          ∑ U : Space.Rect n m d u, ((Space.cylinder U *
            Space.cover (label d b k n h x) (Space.horizontal U false) *
            Space.cover (label d b k n h y) (Space.horizontal U true) : ℝ) : ℂ) *
            ∏ i : Fin m, Side.pulse (board d a u c false) n read L j r s t i.val
              (Column.pair d a u c n U i) (Column.pair d a u c n U (i+1)) := by
  rw [Side.blockTrace_paths (board d a u c false) n b k (faces d a u c false b n)
    w read hl h hj hr hs ht]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (_ * ·) ?_
  rw [Column.sum d a u c n (pattern k (faces d a u c false b n) h x y)
    (fun U => ∏ i : Fin m, Side.pulse (board d a u c false) n read L j r s t i.val
      (U i) (U (i+1)))]
  rw [marks d a u c b k n h x y false, marks d a u c b k n h x y true]
  simp only [Bool.false_eq_true, ite_false, ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread
end
