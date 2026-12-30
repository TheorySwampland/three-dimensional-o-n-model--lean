module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Layout

/-! Regrouping a mixed choice requires only a reindexing of
the observations. The actual widths in a stack can therefore be used
for the tests on the parent and its twenty-seven children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Band.Tree (combine combine_assoc grouped)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B H : Type} [Fintype A] [Fintype B]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {L M l n g q r : ℕ} {m ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : Plan H (volume : Measure (Heights q))}

theorem cast_grid (h : L = M) :
    castWidth (Draw.grid T ν 0 L r m) h = Draw.grid T ν 0 M r m := by
  subst M
  rfl

theorem cast_pair (P : Sensor A 0 L) (Q : Sensor B 0 L) (h : L = M) :
    castWidth (P.pair Q) h = (castWidth P h).pair (castWidth Q h) := rfl

theorem cast_mask (P : Sensor A 0 L) (a : Law A) (S : Set Site) (h : L = M) :
    castWidth (masked P a S) h = masked (castWidth P h) a S := rfl

theorem cast_projects [MeasurableSpace A] {P : Sensor A 0 L}
    (h : Sheet.Projects ν q r m ε P) (e : L = M) :
    Sheet.Projects ν q r m ε (castWidth P e) := by
  subst M
  exact h

variable [Nonempty A] [Nonempty B]

theorem cast_mix (P : Sensor A 0 L) (Q : Sensor B 0 L) (S : Set Site) (h : L = M) :
    castWidth (mix P Q S) h = mix (castWidth P h) (castWidth Q h) S := rfl

theorem group_choice (h : combine g n = M) (P : Sensor A 0 (combine n l))
    (Q : Sensor B 0 (combine n l)) (S : Set Site) :
    Same (grouping h (mix P Q (children g S))) (mix (grouping h P) (grouping h Q) S) :=
  fun i => same_mix_group P Q g S i

omit [Nonempty A] in
theorem grouping_step (h : combine (combine g 1) n = M)
    (e : combine g (combine 1 (combine n l)) = combine M l) (P : Sensor A 0 (combine n l)) :
    Same (castWidth (grouped (grouped P 1) g) e) (grouping h P) :=
  (same_group_group P g 1 (toWidth h l) e).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
