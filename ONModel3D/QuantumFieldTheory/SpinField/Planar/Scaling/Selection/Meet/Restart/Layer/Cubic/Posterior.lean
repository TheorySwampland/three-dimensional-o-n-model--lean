module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Posterior.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AllMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Ratio

/-! The normalized posterior respects cube symmetry at
each formal order. The finite denominator recursion intertwines
before passage to the common Hilbert limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight

open Reading.Orbit.Insertion Reference.Action Reference.Action.Series

variable {hk} {ι : Type} [DecidableEq ι] {x : Action.Series ι (regular hk)}
    {hx : Action.Series.term 0 x = 0} (e : Estimates hk)

theorem onTest_read (g : Γ) (hi : ∀ d, U.onTest hk g (Action.Series.term d x) = Action.Series.term d x)
    (n : ℕ) (d : ι →₀ ℕ) (f : regular hk) :
    U.onTest hk g (read (weight_box e x hx n) (cubes.box n) f d) =
      read (weight_box e x hx n) (cubes.box n) (U.onTest hk g f) d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [recursion,recursion _ _ (U.onTest hk g f),map_sub,U.onTest_finite,
      U.onTest_times,U.onTest_weight e g hi,map_sum]
    refine congrArg (_ - ·) (sum_congr rfl fun b hb => ?_)
    rw [U.onTest_times,U.onTest_finite,U.onTest_weight e g hi,ih b.2 (earlier_mem hb).2]

variable {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem onTest_limit (ht : Approaches (weight_box e x hx) cubes.box T)
    (hi : ∀ g d, U.onTest hk g (Action.Series.term d x) = Action.Series.term d x) (g : Γ) (d : ι →₀ ℕ) (f : regular hk) :
    U.onTest hk g (T d f) = T d (U.onTest hk g f) := by
  apply Subtype.ext
  have hl := ((U.operator g).continuous.tendsto _).comp (ht d f)
  refine tendsto_nhds_unique (hl.congr fun n => ?_) (ht d (U.onTest hk g f))
  exact congrArg Subtype.val (U.onTest_read (hx := hx) e g (hi g) n d f)

theorem onTest_posterior (ht : Predicts (weight_box e x hx) cubes.box T)
    (hi : ∀ g d, U.onTest hk g (Action.Series.term d x) = Action.Series.term d x) (g : Γ) (d : ι →₀ ℕ) (f : regular hk) :
    U.onTest hk g (T d f) = T d (U.onTest hk g f) :=
  U.onTest_limit e ht.approaches hi g d f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
