module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Phase

/-! Read the four phase differences on the actual snapshot. In each shifted word the extraneous primary phase cancels in the circle group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable (s : ℝ) (x : Snapshot N V E) (i : Side E)

theorem observe_site :
    Word.observe G s (word G true false i) x =
      XY.re (phase (G.A x.1.1 (corner G.u G.v i) true) /
        phase (G.A x.1.1 (corner G.u G.v i) false)) := by
  simp only [Word.observe, word, Word.primary, Word.anchor, Bool.false_eq_true, ↓reduceIte, pow_one]
  rfl

theorem observe_center :
    Word.observe G s (word G false false i) x =
      XY.re (phase (x.1.2 (i.1,true)) / phase (x.1.2 (i.1,false))) := rfl

theorem observe_site_shift :
    Word.observe G s (word G true true i) x =
      XY.re (phase (G.A x.1.1 (corner G.u G.v i) false) /
        (phase (x.1.2 (i.1,true)) * phase (G.Z x.1 s x.2 (i,true)))) := by
  simp only [Word.observe, word, Word.shifted, Word.primary, Word.anchor, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, pow_one]
  exact primary_shift (phase (G.A x.1.1 (corner G.u G.v i) true)) _ _ _

theorem observe_center_shift :
    Word.observe G s (word G false true i) x =
      XY.re (phase (G.A x.1.1 (corner G.u G.v i) true) /
        (phase (x.1.2 (i.1,false)) * phase (G.Z x.1 s x.2 (i,true)))) :=
  center_shift _ (phase (x.1.2 (i.1,true))) _ _

theorem spinRate_eq : Rotation.spinRate G x.1 i =
    ∑ p, radius G p false x i / radius G p true x i * Word.observe G s (word G p false i) x := by
  rw [Fintype.sum_bool, observe_site, observe_center]
  simp only [Rotation.spinRate, cross_eq, radius, Bool.false_eq_true, ↓reduceIte]

theorem leafRate_eq (hT : 0 < G.T x.1 s x.2 true i) :
    Rotation.leafRate G s x i =
      ∑ p, (radius G p false x i * radius G (!p) true x i) * Word.observe G s (word G p true i) x := by
  rw [Fintype.sum_bool, observe_site_shift, observe_center_shift]
  change 0 < ‖G.Z x.1 s x.2 (i,true)‖ at hT
  simp only [Rotation.leafRate, Rotation.mixed, Flow.unit, Stream.Graph.T, mul_add,
    Complex.add_re, mixed_re _ _ _ hT, radius, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true]
  rw [mul_comm ‖x.1.2 (i.1,false)‖]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
