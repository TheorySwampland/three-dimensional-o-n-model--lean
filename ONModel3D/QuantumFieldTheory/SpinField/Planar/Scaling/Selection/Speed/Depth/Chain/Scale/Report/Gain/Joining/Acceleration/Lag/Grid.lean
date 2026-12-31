module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same delay for all grid sites including boundary
children. Only the retained graph has to fit into the collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Critical.Interaction (Kernel)
open Mobius.Table (Kit zoom stretch)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

structure Collar (F : Frame κ) (u r δ : ℝ) (a : ℕ) : Prop where
  shift : |r| ≤ 1/6
  narrow : (scale F a).val*u ≤ δ
  inner : 1/6 + δ ≤ u

variable {δ : ℝ}

theorem collar (hr : |r| ≤ 1/6)
    (hd : 0 < δ) (hs : 1/6 + δ ≤ u) :
    ∀ᶠ a in atTop, Collar F u r δ a := by
  have ht := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ F.period_gt F.long_pos))).mul_const u
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const hd] with a ha
  exact ⟨hr,by rw [Slot.scale_val]; exact ha,hs⟩

namespace Collar

variable (w : Collar F u r δ a) {l : ℕ}

def cut (i : Grid l) : Cut F u a where
  z := Shift.position r i
  inside := (add_le_add (Shift.position_le w.shift i) w.narrow).trans w.inner

def move (h : Room F u η γ) (i : Grid l) : Mass F u →L[ℝ] Mass F u := (w.cut i).push h

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (m : Panel h p H U) (l n : ℕ) :=
  ∑ i : Grid l, (w.move h i).comp (m.lift n)

theorem step_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : Panel h p H U} (x : Mass F u) :
    w.step m l n x = ∑ i : Grid l, w.move h i (m.lift n x) := by
  rw [step,_root_.sum_apply]
  rfl

variable {K : Kernel 2} {Δ : ℝ} {k : Kit κ} {m : Panel h p (Space (magneticExtension K) Δ) U}

theorem projected (v : Graph.Model m k) (hn : a+n ≠ 0) (x : U) :
    m.Q (w.step m l n (m.S x)) = m.Q (Shift.lifted (m := m) l r (a+n) (m.S x)) := by
  rw [step_apply,Shift.lifted,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => column v (w.cut i) (Shift.position_le w.shift i) hn x

end Collar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
