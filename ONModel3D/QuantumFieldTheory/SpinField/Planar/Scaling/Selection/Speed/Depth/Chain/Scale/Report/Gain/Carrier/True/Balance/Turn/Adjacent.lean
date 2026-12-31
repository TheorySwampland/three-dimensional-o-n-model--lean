module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Exchange

/-! Project the polarized pair to one reference panel for both choices of center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

def markedReply (p : Law (Word X a)) (y : X → A) (f : Word X s → ℝ) (l d : ℕ)
    (U V : Word X a → ℝ) :=
  polarSum d (fun i =>
    reconstructed p (fun _ => y) ((i:ℝ) • f) (4*l) (d+1) U V -
      reconstructed p (fun _ => y) ((i:ℝ) • f) (4*l) (d+1) 0 V)

set_option maxHeartbeats 600000 in
theorem Tilt.marked_align (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hz : z ∈ box l)
    (hu : ∀ x, |U x| ≤ P.H^11) (hU : ReadsOn (fun i : ↥(box a) => i.val ∈ box (4*l)) U)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box a) => i.val ∈ box (4*l)) V) :
    Moment (p N) k (P.err (24*(d+2)+6)) (fun x =>
      expect (p N) (terminal y) (singleSlot (p N) (terminal y) d E
        (U ∘ crop (h.layout.near_move hz)) (V ∘ crop (h.layout.near_move hz))) x -
      expect (p a) (terminal y) (markedReply (p a) y f l d U V)
        (crop (h.layout.near_move hz) x)) := by
  rw [singleSlot_eq,markedReply,polar_expect,polar_expect,polarSum_sub]
  refine Moment.polar (i := 24*(d+2)+5) h.layout.order (h.layout.powers (Nat.le_succ _)) fun j hj => ?_
  have ht := he.align h h.output hz (ViewMatch.uniform y z a) hu hU hv hV (h.layout.weight hj)
  have hs := he.align h h.output hz (ViewMatch.uniform y z a) (U := 0)
    (fun _ => by rw [Pi.zero_apply,abs_zero]; exact (P.pow_pos _).le)
    (fun _ _ _ => rfl) hv hV (h.layout.weight hj)
  rw [show (0 : Word X a → ℝ) ∘ crop (h.layout.near_move hz) = (0 : Word X N → ℝ) from rfl,
    add_zero] at hs
  refine ((ht.diff hs h.layout.order).relax (j := 24*(d+2)+5) (by omega)).dom fun x => ?_
  simp only [show ∀ F G : Word X N → ℝ, expect (p N) (terminal y) (F-G) x =
      expect (p N) (terminal y) F x - expect (p N) (terminal y) G x from
        fun _ _ => expect_sub _ _ _ _ _,
    show ∀ F G : Word X a → ℝ, expect (p a) (terminal y) (F-G) (crop (h.layout.near_move hz) x) =
      expect (p a) (terminal y) F (crop (h.layout.near_move hz) x) -
      expect (p a) (terminal y) G (crop (h.layout.near_move hz) x) from
        fun _ _ => expect_sub _ _ _ _ _]
  exact le_of_eq (congrArg abs (sub_sub_sub_comm ..))

theorem Tilt.adjacent (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hh : Homogeneous q)
    (hg : ∀ x, |g x| ≤ P.H^8) (hv : v ∈ box l) :
    NormLE q k (P.err (24*(d+2)+7)) (
      predictor (p N) y hq (singleSlot (p N) (terminal y) d E (placed f N 0) (placed g N (-v))) -
      translate hh (-v) (predictor (p N) y hq
        (singleSlot (p N) (terminal y) d E (placed f N v) (placed g N 0)))) := by
  obtain ⟨_,h₁,h₂,_⟩ := h.layout.levels
  have h₀ : (0:Site) ∈ box l := Critical.mem_box_norm.mpr (by simp)
  have ht (z : Site) (hz : z ∈ box l) := he.marked_align h hz
    (placed_bound (P.pow_pos 11).le (g := f)
      (fun x => (he.cell x).trans (P.pow_mono (by decide))) a v)
    (placed_reads hv (by omega) f)
    (placed_bound (P.pow_pos 12).le (g := g)
      (fun x => (hg x).trans (P.pow_mono (by decide))) a 0)
    (placed_reads h₀ (by omega) g)
  have hv' := move_inside hv (by omega : l+s ≤ a)
  have h₀' := move_inside h₀ (by omega : l+s ≤ a)
  have hs := ht 0 h₀
  have ht' := ht (-v) (neg_inside hv)
  rw [placed_crop _ hv',placed_crop _ h₀',zero_add,zero_add] at hs
  rw [placed_crop _ hv',placed_crop _ h₀',neg_add_cancel,add_zero] at ht'
  exact (h.send N).adjacent (h.send a) hh h.layout.order _ _ hs ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
