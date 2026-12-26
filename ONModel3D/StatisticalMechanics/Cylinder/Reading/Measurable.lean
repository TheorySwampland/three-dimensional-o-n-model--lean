module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Projection
import Mathlib.Tactic

/-! Only the normalized direction needs a measurable extension at zero mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

theorem measurable_delta (N L : ℕ+) : Measurable (delta (N := N) (L := L)) :=
  ((measurable_subtypeVal.comp (Frame.measurable_normal (N := N) (L := L))).sub_const
    (north N).val).const_smul (Real.sqrt L.val)

theorem continuous_mode (N L : ℕ+) (A : ℝ) (k : Label) : Continuous (mode (N:=N) (L:=L) A k) := by
  unfold mode
  fun_prop

theorem measurable_Z (N L : ℕ+) (S : Finset Label) (A : ℝ) :
    Measurable (Z S A (N:=N) (L:=L)) :=
  ((measurable_delta N L).comp measurable_snd).prodMk <| Measurable.of_eval fun k : ↥S =>
    ((continuous_mode N L A k.val).measurable.comp measurable_fst).prodMk
      ((continuous_mode N L A k.val).measurable.comp measurable_snd)

theorem borel_full (N : ℕ+) (S : Finset Label) : BorelSpace (Full N S) := by
  let _ : BorelSpace (↥S → Pair N × Pair N) := Pi.borelSpace
  exact Prod.borelSpace

theorem borel_space (N : ℕ+) (S : Finset Label) : BorelSpace (Truncation.Space N S) := by
  let _ : BorelSpace (Mehler.Index N → ℝ) := Pi.borelSpace
  let _ : BorelSpace (Ratio.Space N) := Prod.borelSpace
  let _ : BorelSpace (Ratio.Block N S) := Pi.borelSpace
  exact Prod.borelSpace

theorem measurable_X (N L : ℕ+) (S : Finset Label) (A : ℝ) :
    Measurable (X S A (N:=N) (L:=L)) := by
  let _ := borel_full N S
  let _ := borel_space N S
  exact (continuous_proj N S).measurable.comp (measurable_Z N L S A)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
