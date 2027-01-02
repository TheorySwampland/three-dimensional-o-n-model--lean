module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Refinement
import Mathlib.Tactic.Positivity

/-! Keep the measured rear prior to the last finite change of basis. This permits estimates on each actual relay system to be used at the endpoints of the original column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis

open Finset Network Critical Reference WordJet PowerSeries Filter
open Network.Flow.Mark (Book)
open Relay
open Meet.Weight (actual start)
open Real (exp)
open scoped Classical Topology

variable {κ ι X I : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Book κ) (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {l : Filter ℕ} {w J : ℕ → ℝ}

def observable (s j : ℕ) (v : Spacing) (c : κ) (x y : X) (n : ℕ) :=
  v.val^3 * rear b c v (fun u => coeff n (E s j u x y))

def fee := ∑ a, ∑ c, |B.fold (a,c)|

theorem fee_nonneg : 0 ≤ fee B := by unfold fee; positivity

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [FiniteDimensional ℝ X]
    [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem observable_eq (he : F.ends = b.ends) (s i j : ℕ) (c : κ) (x y : X) (n : ℕ) :
    observable b E s j (scale F i j) c x y n =
      volume F i j * ∑ k, F.ends.left c k * coeff n (E s j (marks F i j k) x y) := by
  rw [observable,← rear_eq F b he,volume_scale]

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem outer_eq (he : F.ends = b.ends) (s i j : ℕ) (x y : X) (n : ℕ) (a : ι) :
    coeff n (outer B E i j s x y a) =
      ∑ c, B.fold (a,c) * observable b E s j (scale F i j) c x y n := by
  rw [outer_coeff,mul_sum]
  exact sum_congr rfl fun c _ => by rw [observable_eq (F := F) b E he,mul_left_comm]

theorem folded (a : ι) (u : κ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ c, |u c| ≤ M) :
    |∑ c, B.fold (a,c)*u c| ≤ fee B * M := by
  have h₀ : ∑ c, |B.fold (a,c)| ≤ fee B := single_le_sum
    (f := fun a => ∑ c, |B.fold (a,c)|) (fun _ _ => by positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ hM)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h c) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Axis
end
