module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope

/-! A common logarithmic position can be measured from either base time, retaining every eventually valid statement about a moving layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Meet.Trajectory (Position)
open Meet.Weight (actual)
variable {τ : ℕ → ℕ} {J : ℕ → ℝ}

structure Admissible (l : Filter ℕ) (w : ℕ → ℝ) (τ : ℕ → ℕ) : Prop where
  visit : Tendsto τ l l
  speed : (w ∘ τ) =O[l] w

theorem initial (l : Filter ℕ) (w : ℕ → ℝ) : Admissible l w id :=
  ⟨tendsto_id,isBigO_refl w l⟩

theorem successor (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) : Admissible l w (fun s => s+1) :=
  ⟨Contact.shifted hw hJ le_rfl,hn⟩

def layerTime (τ : ℕ → ℕ) (i : ℕ → ℤ) (s : ℕ) := move (i s) (τ s)

theorem Admissible.pull (ht : Admissible l w τ) (hw : PositiveScale l w)
    (i : Position l w) {P : ℕ → ℤ → Prop}
    (h : ∀ j : Position l w, ∀ᶠ s in l, P s (j.val s)) :
    ∀ᶠ s in l, P (τ s) (i.val s) := by
  have hv : PositiveScale l (w ∘ τ) := ⟨ht.visit.eventually hw.pos,hw.zero.comp ht.visit⟩
  obtain ⟨j,hj⟩ := select_position hw hv ht.speed i
  obtain ⟨C,hC,h₀⟩ := j.size
  filter_upwards [ht.visit.eventually (Actual.Ancestor.Coordinate.Field.select hw ⌈C⌉₊ h),
    hv.large,h₀] with s hs hu hi
  rw [hj] at hi
  exact hs _ (hi.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (zero_le_one.trans hu)))

theorem Admissible.moved (ht : Admissible l w τ) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (i : Position l w) :
    Tendsto (layerTime τ i.val) l l := by
  refine tendsto_iff_eventually.mpr fun P hP =>
    ht.pull hw i (P := fun t z => P (move z t)) ?_
  intro j
  have he := (Contact.room hw hJ.nonneg hJ.room).interior
  have h₁ := Meet.Trajectory.Large.inside he hw j
  have hm : Tendsto (fun s => move (j.val s) s) l l := by
    refine hJ.moves hw (L := 1) ?_
    filter_upwards [h₁] with s hs
    rw [one_mul]
    exact Nat.cast_le.mpr ((show Nat.dist s (move (j.val s) s) ≤ (j.val s).natAbs by
      unfold Nat.dist move
      omega).trans hs)
  exact hm.eventually hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
