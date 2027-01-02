module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The finite rear weights and the actual volume are counted with the same radius bound, without renormalizing the measured probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open Network Critical

variable {κ : Type} {F : Flow.Frame κ} {B : ℕ}
open Network.Flow.Mark (Book)
variable [Fintype κ] {X : Type} {b : Book κ}
    {E : ℕ → ℕ → List Signal.Mark → X → X → Direction} {x y : X}

def weight (F : Flow.Frame κ) := ∑ c, ∑ a, |F.ends.left c a|

def total (F : Flow.Frame κ) (k : ℕ) := 3 + (1 + readPower k (Panel.length F))

theorem current (hm : 2 ≤ M) (he : F.ends = b.ends) (hv : (Axis.scale F i j).val ≤ M)
    (hw : weight F ≤ M) (hh : h ≤ k)
    (hc : ∀ a, testNorm k 1 (E s j (marks F i j a) x y) ≤ M^readPower k (Panel.length F))
    (c : κ) :
    |Axis.observable b E s j (Axis.scale F i j) c x y h| ≤ M^total F k := by
  have hM : 0 ≤ M := by linarith
  have hg (a) : |coeff h (E s j (marks F i j a) x y)| ≤ M^readPower k (Panel.length F) := by
    refine le_trans ?_ (hc a)
    simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hh (E s j (marks F i j a) x y)
  have ht : ∑ a, |F.ends.left c a| ≤ M :=
    (single_le_sum (f := fun c => ∑ a, |F.ends.left c a|) (fun _ _ => by positivity)
      (mem_univ c)).trans hw
  rw [Axis.observable_eq (F := F) b E he,Axis.volume_scale,abs_mul,
    abs_of_pos (pow_pos (Axis.scale F i j).property _),total,
    pow_add M 3 (1+readPower k (Panel.length F)),pow_add M 1 (readPower k (Panel.length F)),pow_one]
  refine mul_le_mul (pow_le_pow_left₀ (Axis.scale F i j).property.le hv _) ?_
    (abs_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (pow_nonneg hM _))
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg a) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
