module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Label
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Change
import Mathlib.Tactic

/-! At a retained position the observed amplitudes are the old
ones, including after rotation. Positive weight also places every
output center in the common ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open Leaf (Side)
open Five.Angular (Flow)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C δ b K R : ℝ} {t : E → ℝ}

variable {I : Finset E} {j : Spot.Site V E} {z : Mark E} {p : Pair N V E m}

theorem value_eq (hj : ¬Spot.patch G I j) (p : Pair N V E m) (l : Bool) :
    Spot.value G j (Bands.output G I p).1 l = Spot.value G j p.1.1 l := by
  cases j with
  | inl i =>
    change i ∉ Fill.X G I at hj
    simp only [Spot.value, Sum.elim_inl, Bands.output, Fill.replaceWorld, Fill.replace, Graph.A,
      piecewise_eq_of_notMem _ _ _ hj]
  | inr e =>
    change e ∉ I at hj
    have he : (e,l) ∉ Fill.centers I := mt (Fill.mem_centers _).mp hj
    exact piecewise_eq_of_notMem _ _ _ he

theorem level_eq (hj : ¬Spot.patch G I j) (p : Pair N V E m) (C θ : ℝ) :
    Spot.level G C j (Rotation.turn G θ (Bands.output G I p).1) =
      Spot.level G C j (Rotation.turn G θ p.1.1) := by
  rw [Spot.level, Spot.level, Spot.turned, Spot.turned, value_eq hj, value_eq hj]

variable [Fintype E] [Fintype V]

omit [DecidableEq V] in
theorem retained_ball (hw : 0 < Bands.weight G t Δ C K R z p) {e : E} (he : e ∉ z.2) :
    Fill.InBall C p.1.1.2 e :=
  (Label.eligible_of_keep (Label.keep_ne_zero (prob_ne hw) he)).1.2

theorem output_ball (hw : 0 < Bands.weight G t Δ C K R z p) (e : E) :
    Fill.InBall C (Bands.output G z.2 p).1.2 e := by
  by_cases he : e ∈ z.2
  · have hy : Fill.worldWeight G Δ C R z.2 p.2 ≠ 0 := right_ne_zero_of_mul (density_ne hw)
    have hb : Fill.InBall C p.2.1.2 e := Fill.weight_ball (left_ne_zero_of_mul hy) he
    simpa [Fill.InBall, Bands.output, Fill.replaceWorld, Fill.replace, he] using hb
  simpa [Fill.InBall, Bands.output, Fill.replaceWorld, Fill.replace, he] using retained_ball hw he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose
end
