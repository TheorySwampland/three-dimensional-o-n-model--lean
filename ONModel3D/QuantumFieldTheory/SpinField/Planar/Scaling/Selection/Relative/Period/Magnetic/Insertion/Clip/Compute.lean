module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Score
import Mathlib.Tactic.Abel

/-! Evaluate the clipped root in coordinates of the selected pins. The subtraction is over precisely those pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Chain (field root)
open Tree.Route (sample)
open Flow.Mark (Leg)
variable [Fintype ι] (e : Pins w ι)

theorem count_iff (F : Network.Flow.Frame κ) (N : Tuning κ) (j : ℕ) :
    (∑ i, countAt F N j y (w.2 (e.pos i)).pin) = 0 ↔
      ∀ i, width F N j * (e.unit i).2.val < radius (y-(e.unit i).1) := by
  have hz (i : ι) : countAt F N j y (w.2 (e.pos i)).pin = 0 ↔
      width F N j * (e.unit i).2.val < radius (y-(e.unit i).1) := by
    rw [countAt_zero,Pins.unit]
    cases w.2 (e.pos i) <;> rfl
  refine ⟨fun h i => (hz i).mp (Nat.eq_zero_of_le_zero (le_trans
    (single_le_sum (f := fun k => countAt F N j y (w.2 (e.pos k)).pin)
      (fun k _ => Nat.zero_le _) (mem_univ i)) h.le)),fun h => ?_⟩
  exact sum_eq_zero fun i _ => (hz i).mpr (h i)

omit [Fintype ι] in
theorem adjust_pin (F : Network.Flow.Frame κ) (N : Tuning κ) (i : ι) :
    adjust F N y (w.2 (e.pos i)).pin = unitTest F N (e.unit i) y := by
  rw [Pins.unit]
  cases w.2 (e.pos i) <;> rfl

variable {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (D₁ : Matrix κ κ J)
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    {Z : Family → J} (hz : b.Printed L D F Z) (hw : Proper F w)

include hf he hp hz hw

theorem compute (D₂ : Matrix κ κ J) (c : ℕ → J) (j : ℕ)
    (hc : score (charge F N j y) w = ∑ i, charge F N j y (w.2 (e.pos i)).pin) :
    root b L (test (charge F N j y) L (K y) (c j)) D y D₂ (F := F) w =
      subtract F N e.unit (field b L D D₁ K F w) c (Z w) j y := by
  have ht := active b L (K y) (test (charge F N j y) L (K y) (c j)) D D₁ D₂
    hf he hp charge_local (keep J) (cost (c j))
    (fun v _ hv => test_word _ _ _ _ hv) hw
  rw [ht]
  dsimp only
  rw [b.state_eq L D hz hw.legal hw.tuned,hc,cost,keep,Prod.fst_sum,Prod.snd_sum]
  rw [neg_mul,smul_mul_assoc,← sub_eq_add_neg,subtract,Chain.field_legal b L D D₁ hf K hw.legal]
  refine congrArg₂ (fun x z : J => x-z) ?_ ?_
  · simp only [charge,count_iff e F N j,raw,Chain.intensity]
    split <;> simp
  refine congrArg (fun a : ℝ => a • (c j * L (b.state L D F w))) (sum_congr rfl fun i _ => ?_)
  exact adjust_pin e F N i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
