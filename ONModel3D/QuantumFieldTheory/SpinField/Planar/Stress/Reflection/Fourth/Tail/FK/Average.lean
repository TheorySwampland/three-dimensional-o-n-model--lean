module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Fubini
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrating over the observations outside the unresolved sites -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open MeasureTheory Construction.WallGate.Angle

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {x y : E → V} {J K L : E → ℝ} {M S T : Finset V} {C : ℝ} {d : E → Bool}

private theorem continuous_sum (M : Finset V) {g : (V → I) → (V → Bool) → ℝ}
    (hc : ∀ τ, Continuous (fun u => g u τ)) :
    Continuous fun b => ∑ τ, ∫ u, ∑ c, g (put M b u) (signPut M τ c)
        ∂Measure.pi fun _ => amplitudePrior := by
  refine continuous_finsetSum _ fun τ _ => ?_
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : V => amplitudePrior)
      (f := fun b u => ∑ c, g (put M b u) (signPut M τ c))
      (continuous_finsetSum _ fun c _ => (hc _).comp (continuous_put_pair M)) isCompact_univ

def test (x y : E → V) (J K L : E → ℝ) (d : E → Bool) (P : (E → Bool) → Prop) :=
  ∫ u, ∑ c, read x y J K L d P u c ∂Measure.pi fun _ => amplitudePrior

theorem Sealed.test_le (h : Sealed x y L M d) (hk : 0 ≤ K) (hl : 0 ≤ L) (hkj : K ≤ J)
    (hms : Disjoint M S) (hmt : Disjoint M T) (hst : Disjoint S T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (hc : ∀ t : ℝ, 0 < t → cross x y K (pinField S t) (pinField T t) ≤ C)
    {P : (E → Bool) → Prop} (hp : ∀ b, P b → blocked x y M T b) :
    test x y J K L d P ≤ 2 * C * test x y J K L d (fun _ => True) := by
  have hs (P : (E → Bool) → Prop) := continuous_read x y J K L d P
  have hi P := (continuous_sum M (g := read x y J K L d P) (hs P)).integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ => amplitudePrior) (.of_compactSpace _)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card (V → Bool) : ℝ))).mp
  unfold test
  rw [mul_left_comm _ (2 * C), ← integral_put M _ (hs P),
    ← integral_put M _ (hs (fun _ => True)), ← integral_const_mul]
  refine integral_mono (hi P) ((hi _).const_mul _) ?_
  intro b
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun τ _ => h.integral hk hl hkj hms hmt hst he hc hp b τ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
