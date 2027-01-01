module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Leakage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same weight and inverse bounds for all boxes along the reverse walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table)
open Marginal
open Update (Layers)
open Real (exp)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {m M n k r J t : ℕ} {H : ℕ → Layers A} {C B D c δ : ℝ}
    {hp : ∀ S x, 0 < entries p S x}

def Weights (hp : ∀ S x, 0 < entries p S x) (H : ℕ → Layers A) (k J m M : ℕ) (B : ℝ) :=
  ∀ n ≤ combine M m,
    let μ := table p hp (box n)
    let W := Marginal.weight H n
    BoundedJet μ k J B W ∧ ∀ {I : Type} (d : Word A n → I),
      BoundedJet μ k J B (fun y => (project univ μ.mass d W y)⁻¹)

theorem Weights.mono (h : Weights hp H k J m M B) (hB : B ≤ C) :
    Weights hp H k J m M C :=
  fun n hn => ⟨(h n hn).1.mono hB,fun {_} d => ((h n hn).2 d).mono hB⟩

theorem Weights.pair (h : Weights hp H k J m M B) (hr : 0 < r)
    (hj : 2*(2*r) ≤ J) (hn : n ≤ combine M m) {I : Type} (d : Word A n → I) :
    let μ := table p hp (box n)
    let W := Marginal.weight H n
    BoundedJet μ k (2*(2*r)) B W ∧
      BoundedJet μ k (2*r) B (fun y => (project univ μ.mass d W y)⁻¹) :=
  ⟨Decay.lower (h n hn).1 le_rfl (by omega) hj,
    Decay.lower ((h n hn).2 d) le_rfl (by omega) (by omega)⟩

def demand (k r : ℕ) := max (2*(2*r)) (Exterior.input k r)

theorem demand_two (k : ℕ) (hr : 0 < r) : 2 ≤ demand k r :=
  (show 2 ≤ 2*(2*r) by omega).trans (le_max_left ..)

theorem input_pos (k : ℕ) (hr : 0 < r) : 0 < Exterior.input k r := by
  unfold Exterior.input
  positivity

theorem centered (hB : 1 ≤ B) (hD : 0 ≤ D) (hr : 0 < r) (hn : n ≤ M)
    (hw : Weights hp H k J m M B) (hj : 2*(2*r) ≤ J)
    {f : Word A n → Direction} (hf : BoundedJet (table p hp (box n)) k J D f) :
    BoundedJet (table p hp (box M)) k r (initial B D)
      (crop hn (centeredTest (table p hp (box n)) (Exterior.read (box (n/4)))
        (Marginal.weight H n) f)) := by
  obtain ⟨hw',hi⟩ := hw.pair hr hj (hn.trans (le_combine M m)) (Exterior.read (box (n/4)))
  have he := conditional_gross _ hw' hi (Decay.lower hf le_rfl (by omega) hj)
  exact crop_bound hp hr hn
    (((Decay.lower hf le_rfl hr (by omega)).minus he hr).mono (center_le hB hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
