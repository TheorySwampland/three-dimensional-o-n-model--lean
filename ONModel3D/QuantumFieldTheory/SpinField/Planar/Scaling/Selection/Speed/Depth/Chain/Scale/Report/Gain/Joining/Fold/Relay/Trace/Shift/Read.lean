module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compose the signed finite row as a whole, preserving the cancellations between different words of the outer template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Finset Network WordJet PowerSeries Lag
open Network.Flow.Mark (Book)
open scoped Classical

variable {X I κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype I] [Fintype κ] {F : Flow.Frame κ} {b : Book κ}
    {E : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {s j i n h : ℕ} {x y : X} {z : κ}
    {T : FormalMultilinearSeries ℝ X X} (u : Module.Basis I ℝ X)

def row (F : Flow.Frame κ) (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    (s j i h : ℕ) (z : κ) (x y : X) :=
  C (Lag.volume F i h) * ∑ a, C (F.ends.left z a)*E s j (marks F i h a) x y

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem coefficient (he : F.ends = b.ends) :
    coeff n (row F E s j i h z x y) =
      Axis.observable b E s j (Axis.scale F i h) z x y n := by
  rw [Axis.observable,← Axis.rear_eq F b he,← Axis.volume_scale]
  simp only [row,coeff_C_mul,map_sum]

omit [Fintype κ] in
theorem projected (h₀ : T 0 = 0)
    (hG : ∀ a r, Arm.Graded (fun x => E s j (marks F i h a) x (u r))) :
    pull u T (fun r x => row F E s j i h z x (u r)) x y =
      C (Lag.volume F i h) * ∑ a, C (F.ends.left z a)*
        pull u T (fun r x => E s j (marks F i h a) x (u r)) x y := by
  let Y a r x := C (F.ends.left z a)*E s j (marks F i h a) x (u r)
  have hY a r : Arm.Graded (Y a r) := (Arm.Graded.constant _).mul (hG _ _)
  unfold row
  rw [Lag.Panel.pull_mul u h₀ _ (fun r x => ∑ a, Y a r x) (fun r => Arm.Graded.sum fun a _ => hY a r),
    Lag.Panel.pull_sum u h₀ Y hY]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  exact Lag.Panel.pull_mul u h₀ _ _ (hG a) x y

def weight (F : Flow.Frame κ) : ℝ := ∑ z, ∑ a, |F.ends.left z a|

theorem change {M : ℝ} (hM : 0 ≤ M) (h₀ : T 0 = 0)
    {G : ℕ → ℕ → List Signal.Mark → X → X → Direction} {v : ℕ}
    (hG : ∀ a r, Arm.Graded (fun x => G v h (marks F i h a) x (u r)))
    (hp : ∀ a, |Lag.volume F i h * (coeff n (E s j (marks F i h a) x y) -
      coeff n (pull u T (fun r x => G v h (marks F i h a) x (u r)) x y))| ≤ M) :
    |coeff n (row F E s j i h z x y) -
      coeff n (pull u T (fun r x => row F G v h i h z x (u r)) x y)| ≤ weight F*M := by
  rw [projected u h₀ hG]
  have he : ∑ a, |F.ends.left z a| ≤ weight F :=
    single_le_sum (f := fun z => ∑ a, |F.ends.left z a|) (fun _ _ => by positivity) (mem_univ z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hM)
  simp only [row,coeff_C_mul,map_sum]
  rw [← mul_sub,← sum_sub_distrib,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub,mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (hp a) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
