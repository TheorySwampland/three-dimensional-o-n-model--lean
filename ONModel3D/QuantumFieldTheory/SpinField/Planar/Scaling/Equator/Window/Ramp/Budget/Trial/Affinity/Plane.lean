module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Weighted sums of pinned angle partitions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist

variable {S T : Finset V} {x y : E → V} {J : E → ℝ}
variable {f g : V → V} {a b c d : V → ℝ} {k l : V → ℕ}

abbrev Assignment (V : Type) := (V → Bool) → (V → Bool) → V → Circle

theorem plane_sum (x y : E → V) (J : E → ℝ)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hl : OnPins S l) (hk : OnPins S k)
    (z : Assignment V) (hr : ∀ r s, XY.re ∘ z r s = labels f a r)
    (hi : ∀ r s, XY.im ∘ z r s = labels g b s) :
    (∑ r, ∑ s, monomial l r * monomial k s * pinned S (graphWeight x y J) (z r s)) =
    Orthogonal.pair (powers x y (vertical S f)) (powers x y (vertical S g))
      (edges S x y J a) (edges S x y J b) l k := by
  let H r s := plane S x y ∅ J (labels f a r) (labels g b s) 0
  have hc (r s) : Continuous (H r s) := continuous_plane _ _ _ _ _ _ _ _
  have he (r s) : pinned S (graphWeight x y J) (z r s) =
      ∫ η, H r s (planarCoords η) ∂spinProduct 2 V := by
    rw [← tilted_zero S ∅ x y J,tilted_eq,hr,hi]
  apply mul_left_cancel₀ (signCount_pos V).ne'
  let M := Measure.pi fun _ : V => amplitudePrior
  let G (r s : V → Bool) (u : V → I) :=
    ∑ c, ∑ d, monomial l r * monomial k s * H r s (signedPair u c d)
  have hG (r s) : Integrable (G r s) M :=
    (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
      ((hc r s).comp (continuous_signedPair _ _)).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hp (r s) : signCount V * (monomial l r * monomial k s *
      pinned S (graphWeight x y J) (z r s)) = ∫ u, G r s u ∂M := by
    rw [he,mul_left_comm,integral_planar_average (hc r s)]
    simp only [G,M,← Finset.mul_sum,integral_const_mul]
  simp only [Finset.mul_sum,hp]
  simp_rw [← integral_finsetSum _ (fun s _ => hG _ s)]
  rw [← integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => hG r s),
    Orthogonal.pair,← integral_const_mul]
  exact integral_congr_ae (.of_forall (sign_plane x y J hf hg hl hk a b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
