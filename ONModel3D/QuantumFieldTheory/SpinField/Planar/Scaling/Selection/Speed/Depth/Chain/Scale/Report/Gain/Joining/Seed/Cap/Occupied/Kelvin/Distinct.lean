module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Separation

/-! Distinctness is needed separately on each original plane. The strict inversion gap excludes every collision between the two words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open Finset Critical Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Initial.Window (encoded)
open Reverse (Outside product)
open scoped Classical

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {c : Point 2} {r : Spacing}
    {x : ι → Leg} {y : ι' → Leg}

omit [Fintype ι] [Fintype ι'] in
theorem separate (hx : ∀ i, Outside c r.val (x i)) (hy : ∀ j, Outside c r.val (y j))
    (i : ι) (j : ι') : (x i).1 ≠ (Reverse.opposite c r.val (y j)).1 := by
  intro he
  have hl := hy j |>.inside r.property
  change (x i).1 = Reverse.reflected c r.val (y j).1 at he
  rw [← he] at hl
  exact (lt_asymm (hx i) hl)

omit [Fintype ι] [Fintype ι'] in
theorem distinct (hx : ∀ i, Outside c r.val (x i)) (hy : ∀ j, Outside c r.val (y j))
    (hi : Function.Injective fun i => (x i).1) (hj : Function.Injective fun j => (y j).1) :
    Function.Injective fun i => (Sum.elim x (Reverse.opposite c r.val ∘ y) i).1 := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hi h)
  · exact (separate hx hy i j h).elim
  · exact (separate hx hy j i h.symm).elim
  exact congrArg Sum.inr (hj (Reverse.reflected_injective c r.property h))

theorem raw (K : Interaction.Kernel 2) (Δ : ℝ)
    (hx : ∀ i, Outside c r.val (x i)) (hy : ∀ j, Outside c r.val (y j))
    (hi : Function.Injective fun i => (x i).1) (hj : Function.Injective fun j => (y j).1) :
    Grade.law K Δ (product x * product (Reverse.opposite c r.val ∘ y)) =
      Mobius.Table.value K (encode Δ (product x) * opposite c r Δ (encode Δ (product y))) := by
  have he := word_law K Δ (distinct hx hy hi hj)
  rw [Reverse.two_words,map_mul (encode Δ),word_opposite Δ hy] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
