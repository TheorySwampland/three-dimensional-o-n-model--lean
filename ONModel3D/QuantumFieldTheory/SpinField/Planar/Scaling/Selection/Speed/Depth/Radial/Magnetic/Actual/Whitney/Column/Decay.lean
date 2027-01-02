module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
import Mathlib.Tactic.Positivity

/-! The single posterior display controls the full retained column, with one decay exponent and one moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Reverse (normAt)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}
    {F G : Layers A} {f g : Word A s → ℝ}

open MeasureTheory
open Update.Clip (order)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η : ℝ}

theorem decay (hr : Potential.Screen ν η) (m d k : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {H V : Layers A}, Step ν hc q z η → Decays q (order d k) δ 1 H →
        Decays q (order d k) δ 1 V → Decays z k c C (finite hc hq (d+1) H V) := by
  choose c hc C hC hu using fun i => Potential.tail hr m i k (by omega) hδ zero_lt_one
  let S := range (d+1)
  have hS : S.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j,_,hj⟩ := exists_min_image S c hS
  refine ⟨c j,hc j,∑ i ∈ S, C i,sum_pos (fun i _ => hC i) hS,?_⟩
  intro A _ _ _ _ q z K hi hq hz H V hs hf hv
  refine Decays.sum (D := C) ?_ (by omega)
  intro i h
  have ho : input i k ≤ order d k :=
    (le_sup (f := fun i => input i k) h).trans (le_max_right ..)
  exact (hu i hi hq hz hs (hf.mono ho le_rfl le_rfl) (hv.mono ho le_rfl le_rfl)).mono
    le_rfl (hj i h) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
