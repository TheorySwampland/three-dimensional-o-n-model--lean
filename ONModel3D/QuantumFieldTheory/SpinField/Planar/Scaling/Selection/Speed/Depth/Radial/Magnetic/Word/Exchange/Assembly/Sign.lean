module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Reference

/-! Use the measured mixed pair only for a constant-term sign. The shifted tests supply all other coefficients later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace pointKernel)
open Entry (sample)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d n : ℕ}
    {K : Channel (width m) A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {a b : Direction}
    {x₀ x₁ : Station.Point K j d}
local notation "S" => box (extentBox m j)

def Sign (K : Channel (width m) A) (Q : Model (StateSpace A m j))
    (mark : Fin 2 → A → ℝ) (n : ℕ) (a b : Direction) : Prop :=
  ∀ z : Site, ‖z‖ ≤ 2*(width m:ℝ) → ∀ (hz : z ∈ S)
    (ht : Entry.support K (0,{axis n}) ⊆ S) (i : Fin 2),
      |coeff 0 (paired Q (pointKernel A ⟨z,hz⟩) (sample K _ ht) (Lift.read mark a i)
        (Lift.at_site (axis n) (Lift.read mark b i))) - 1| ≤ 1/16

theorem Sign.offset (h : Sign K Q mark n a b)
    (hz : x₀.parent = 0) (hu : x₁.parent = axis n) (i : Fin 2) (o : Station.Offset m) :
    |coeff 0 (Q.law (x₀.field mark a i o*x₁.raised mark b i))-1| ≤ 1/16 := by
  have hi : ‖x₀.loc o‖ ≤ 2*(width m:ℝ) := by
    rw [Station.Point.loc,hz,smul_zero,zero_add]
    exact Station.offset o
  have he : Entry.support K (0,{axis n}) ⊆ S := hu ▸ x₁.letter.within
  rw [x₁.raised_at hu he]
  exact h _ hi (x₀.child o).property he i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
