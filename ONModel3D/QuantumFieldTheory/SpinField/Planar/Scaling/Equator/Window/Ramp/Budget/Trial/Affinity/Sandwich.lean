module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Endpoints

/-! # Bounds relative to a pair of common positive pins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {a b c d : V → ℝ}

def reading (S T : Finset V) (x y : E → V) (J : E → ℝ) (f g : V → V)
    (a b c d : V → ℝ) : ℝ :=
  response (powers x y (vertical (S ∪ T) f)) (powers x y (vertical (S ∪ T) g))
    (coupling S T x y J a c) (coupling S T x y J b d)

theorem Separate.parallel_bound (hs : Separate S T x y J) (hJ : 0 ≤ J)
    (f g : V → V) (ha : ∀ i, |a i| ≤ 1) (hb : 0 ≤ b)
    (hc : ∀ i, |c i| ≤ 1) (hd : 0 ≤ d) :
    reading S T x y J f g a b 1 0 * reading S T x y J f g 1 0 c d ≤
      reading S T x y J f g 1 0 1 0 * reading S T x y J f g a b c d := by
  have h : ∀ i, |(1 : V → ℝ) i| ≤ (1 : V → ℝ) i := fun _ => (abs_one : |(1:ℝ)| = 1).le
  have hn := parallel (powers x y (vertical (S ∪ T) f)) (powers x y (vertical (S ∪ T) g))
    (coupling_positive (S := S) (T := T) (x := x) (y := y) hJ (zero_le_one : (0 : V → ℝ) ≤ 1) zero_le_one)
    (coupling_positive (S := S) (T := T) (x := x) (y := y) hJ (le_refl (0 : V → ℝ)) le_rfl)
    (coupling_dom hJ (c := 1) ha h) (coupling_incr hJ le_rfl le_rfl hb le_rfl)
    (coupling_dom hJ (d := 1) h hc) (coupling_incr hJ le_rfl le_rfl le_rfl hd)
    (hs.single (a := a) (b := c) (c := 1) (d := 1))
  rw [hs.combine,hs.combine] at hn
  exact hn

theorem Separate.orthogonal_bound (hs : Separate S T x y J) (hJ : 0 ≤ J)
    (f g : V → V) (ha : ∀ i, |a i| ≤ 1) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ 1) :
    reading S T x y J f g 1 0 0 1 * reading S T x y J f g a b c d ≤
      reading S T x y J f g 1 0 c d * reading S T x y J f g a b 0 1 := by
  have h : ∀ i, |(0 : V → ℝ) i| ≤ (0 : V → ℝ) i := fun _ => (abs_zero : |(0:ℝ)| = 0).le
  have hn := opposed (powers x y (vertical (S ∪ T) f)) (powers x y (vertical (S ∪ T) g))
    (coupling_positive (S := S) (T := T) (x := x) (y := y) hJ (zero_le_one : (0 : V → ℝ) ≤ 1) le_rfl)
    (coupling_positive (S := S) (T := T) (x := x) (y := y) hJ (le_refl (0 : V → ℝ)) zero_le_one)
    (coupling_dom hJ (c := 1) ha h) (coupling_incr hJ le_rfl zero_le_one hb le_rfl)
    (coupling_incr hJ zero_le_one le_rfl le_rfl hc) (coupling_dom hJ (d := 1) h hd)
  rw [hs.combine,hs.combine] at hn
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
