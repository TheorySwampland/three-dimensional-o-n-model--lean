module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Telescope
import Mathlib.Tactic.Positivity

/-! Restore the unmarked table at finite depth. Every positive
depth ends with an arm, hence the relation is supported in the
part of the local graph space admitting all small translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius)
open Joint.Change (exterior)
open Mobius.Table (act state)
open Network.Flow.Slot (Block)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : High.Panel h p (Space (magneticExtension K) Δ) U}

namespace Model

def raw (m : High.Panel h p (Space (magneticExtension K) Δ) U) :=
  High.renewal (fun j => m.a • h.advance j) (p.column η) m.D m.r

variable (v : Model m k)
include v

theorem expand (hx : Related K Δ k m.a η S x X) (n : ℕ) :
    Related K Δ k m.a η (fun y => n ≠ 0 → Safe y)
      (raw m n x) ((m.a*γ)^n • (unitStep F Δ ^ n) X) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [raw,High.renewal,pow_zero,pow_zero,one_smul]
      change Related K Δ k m.a η _ x X
      clear ih
      induction hx with
      | atom y _ => exact .atom y (fun h => (h rfl).elim)
      | zero => exact .zero
      | add _ _ h₁ h₂ => exact h₁.add h₂
      | smul c _ h₁ => exact .smul c h₁
    | succ n =>
      have hr {z : Mass F u} {Y : Mobius.Table} (hz : Related K Δ k m.a η Safe z Y) :
          Related K Δ k m.a η (fun y => n+1 ≠ 0 → Safe y) z Y := by
        have he : (fun y => n+1 ≠ 0 → Safe y) = (Safe : Local F u → Prop) := by
          funext y
          simp
        rw [he]
        exact hz
      rw [raw,High.renewal,_root_.add_apply,_root_.sum_apply,v.telescope,smul_add,smul_sum]
      apply Related.add (hr (hx.advance h m.positive n))
      refine Related.sum _ fun j hj => hr ?_
      have hu := ih (n-j) (by omega)
      have he := v.reads hu
      rw [map_smul] at he
      change Related K Δ k m.a η Safe
        ((m.a • h.advance j) (p.column η (m.D (m.r (raw m (n-j) x))))) _
      have hc := related_column (K := K) (a := m.a) (η := η) p v.prints h.fit
        (m.D (m.r (raw m (n-j) x)))
      have ha := hc.advance h m.positive j
      rw [he,map_smul m.D,map_smul (insert k),map_smul (program K Δ k F j),smul_smul,← pow_add,
        show j+1+(n-j)=n+1 by have := mem_range.mp hj; omega] at ha
      rw [he,map_smul m.D]
      exact ha

theorem restore (hx : Related K Δ k m.a η S x X) (n : ℕ) :
    Related K Δ k m.a η (fun y => n ≠ 0 → Safe y) (m.lift n x) ((unitStep F Δ ^ n) X) := by
  have ht := Related.smul (((m.a*γ)⁻¹)^n) (v.expand hx n)
  rw [smul_smul,← mul_pow,inv_mul_cancel₀ (mul_pos m.positive h.radius).ne',one_pow,one_smul] at ht
  exact ht

theorem restore_shift (hx : Related K Δ k m.a η S x X) {n : ℕ}
    (hn : n ≠ 0) {z : Point 2} (hz : ‖z‖ ≤ 1/6) :
    Related K Δ k m.a η (fun _ => True) (Shift.move z (m.lift n x))
      (zoom Δ z 1 ((unitStep F Δ ^ n) X)) := by
  have ht := v.restore hx n
  have he : (fun y => n ≠ 0 → Safe y) = (Safe : Local F u → Prop) := by
    funext y
    simp [hn]
  rw [he] at ht
  exact ht.shift h.fit hz

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
