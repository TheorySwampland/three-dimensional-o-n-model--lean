module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkKernel

/-! Retain the inserted site in the physical bulk formula. The exterior observable may vary from cell to cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)


variable {b : ℝ} {y : Space}

variable {B : Kernel} {a₀ : Wide} {E : Set (Flow.Family × Space)}

def display (F : Frame κ) (T : Tuning κ) (b r : ℝ) (E : Set (Flow.Family × Space))
    (W : Values) (V : Site → Values) (d : Vector F) (A : Dual F) (L : Table.Map ℕ)
    (w : Flow.Family) (y : Space) :=
  (domain F T ∩ E).indicator (fun p =>
    mass F T b p.1 p.2 * localValue F T W (V (site r p.2)) d A L p.1
      (ball F T b p.1 p.2)) (w,y)

theorem cell_reads (hy : y ∈ region r X)
    (f : Table.Map (Site × Fiber F u r X)) (V : Site → Values)
    (hf : ∀ z, Slot.price F a.val z.2.val * f z = amount c z.2.val * V z.1 z.2.val) :
    Reads F u r (insert (site r y) X) false a (Shell.test f (site r y)) c (V (site r y)) := by
  intro q hq
  have hh := hq.enlarge le_rfl
    (Finset.insert_subset (show site r y ∈ X from hy) (Finset.Subset.refl _))
  exact (congrArg (Slot.price F a.val q * ·) (Shell.test_eq f (site r y) hh)).trans
    (hf (site r y,⟨q,hh⟩))

theorem display_at (h : Ample F T K) (hs : Setup F T u) (hb : Size F u r b)
    (hc : 1 ≤ c) (ha : a₀.val ≤ a.val) {z : Table.Map Flow.Family} {W : Values}
    (hz : Scalar F a₀ z c W) (d : Vector F) (A : Dual F) (L : Table.Map ℕ)
    (w : Fiber F u r X) (hy : y ∈ region r X)
    (f : Table.Map (Site × Fiber F u r X)) (V : Site → Values)
    (hf : ∀ z, Slot.price F a.val z.2.val * f z = amount c z.2.val * V z.1 z.2.val) :
    Slot.price F a.val w.val * (weight F T b a E w.val y *
      placed (action F T K a₀ hc z d A L) F T b a f w.val y) =
        amount c w.val * display F T b r E W V d A L w.val y := by
  by_cases he : (w.val,y) ∈ domain F T ∩ E
  · have ht := action_value (p := point F T b a w.val y) hs hc
      (site_input h hs hb w.property he.1) ha hz (cell_reads hy f V hf) d A L
    rw [weight,display,indicator_of_mem he,indicator_of_mem he,placed]
    dsimp only
    have hp := Slot.price_pos F a.val w.val
    rw [mul_assoc (mass ..),mul_left_comm (Slot.price ..),
      ← mul_assoc (Slot.price ..),mul_div_cancel₀ _ hp.ne',mul_left_comm (amount ..)]
    exact congrArg (mass F T b w.val y * ·) ht
  simp only [weight,display,indicator_of_notMem he,zero_mul,mul_zero]

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
