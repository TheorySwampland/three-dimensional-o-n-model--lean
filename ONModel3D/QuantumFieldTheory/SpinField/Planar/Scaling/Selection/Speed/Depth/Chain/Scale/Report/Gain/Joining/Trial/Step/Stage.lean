module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Window

/-! One fixed transfer with its projection, geometry, and conditional sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}

/-- The finite prerequisites on a single pair of boxes. The constants
and the offset are specified independently of the test weights. -/
structure Stage (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R)
    (p : Letters U) (F : ∀ s, Word U s → ℝ) (q : Letters V) (G : ∀ s, Word V s → ℝ)
    (L' L M' M : ℕ) (a C ε H E : ℝ) : Prop where
  exact : J.Exact p q
  projected : J.Projected q G L a C ε
  aligned : J.Aligned T L M
  draw : J.Draw T p q F L' L M' M H E
  fine : Homogeneous p
  coarse : Homogeneous q
  positive : ∀ S x, 0 < entries q S x
  room : 3*R+2*L+M*L^4 ≤ 8*R
  room' : 3*R'+2*L'+M'*L'^4 ≤ 8*R'
  width : 3*L ≤ M*L^4
  error : 0 ≤ E

omit [Fintype V] [MeasurableSpace V] in
theorem matches_refl (y : Word V (8*R)) : Matches y y := fun _ _ => rfl

theorem Stage.window (s : Stage J T p F q G L' L M' M a C ε H E) {i : Site}
    (hi : i ∈ box (3*R+2*L)) : StatisticalMechanics.move i (box (M*L^4)) ⊆ box (8*R) :=
  Thin.inside s.room hi

theorem Stage.window' (s : Stage J T p F q G L' L M' M a C ε H E) {i : Site}
    (hi : i ∈ box (3*R'+2*L')) : StatisticalMechanics.move i (box (M'*L'^4)) ⊆ box (8*R') :=
  Thin.inside s.room' hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
