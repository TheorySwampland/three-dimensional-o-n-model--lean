module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Order

/-! The limits of the readings at one moved centre. A chain commutes with translations, so every value is the integral of one fixed profile against the moved measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {h₀ k : Measure Space} {ω κ ζ φ f : Space → ℝ} {l : ℝ} {p : Space}

/-- A profile read against the measure k around p. -/
def at_centre (k : Measure Space) (p : Space) (H : Space → ℝ) : ℝ := ∫ x, H (x-p) ∂k

theorem tail_shift (U : Space → ℝ) (L : List (Space → ℝ)) (f : Space → ℝ) (p x : Space) :
    tail U (L.map (shift p)) (shift p f) x = tail U L f (x-p) := by
  induction L generalizing x with
  | nil => exact pot_shift U f p x
  | cons φ L ih =>
    rw [List.map_cons,tail_cons,tail_cons,← pot_shift]
    refine congrArg (fun F => pot U F x) (funext fun y => ?_)
    rw [ih,shift,shift]

theorem ordered_shift (U : Space → ℝ) (k : Measure Space) (φ : Space → ℝ) (L : List (Space → ℝ))
    (f : Space → ℝ) (p : Space) :
    ordered U k (shift p φ :: L.map (shift p)) (shift p f) =
      at_centre k p fun x => φ x * tail U L f x := by
  simp only [ordered,tail_shift]
  rfl

theorem ordered_punch (U : Space → ℝ) (k : Measure Space) (L : List (Space → ℝ)) (f : Space → ℝ) :
    ordered (punch U) k L f = ordered U k L f := by
  cases L with
  | nil => rfl
  | cons φ L => simp only [ordered,tail_punch]

theorem target_punch (L : List (Space → ℝ)) (f : Space → ℝ) :
    target h₀ k (punch U) L f = target h₀ k U L f := by
  cases L with
  | nil => rfl
  | cons φ L => simp only [target_cons,ordered_punch]

theorem target_none : target h₀ k U [] (shift p f) = at_centre h₀ p f := rfl

theorem target_one : target h₀ k U [shift p φ] (shift p f) = at_centre k p fun x => φ x * pot U f x := by
  rw [target_cons,perm_one]
  exact ordered_shift U k φ [] f p

theorem target_two (φ ψ : Space → ℝ) : target h₀ k U [shift p φ,shift p ψ] (shift p f) =
    at_centre k p (fun x => φ x * chained U ψ (pot U f) x) +
      at_centre k p (fun x => ψ x * chained U φ (pot U f) x) := by
  rw [target_cons,perm_two]
  have h (a b : Space → ℝ) := ordered_shift U k a [b] f p
  simp only [tail_cons,tail_nil,List.map_cons,List.map_nil] at h
  exact congrArg₂ _ (h φ ψ) (h ψ φ)

theorem target_three (φ ψ : Space → ℝ) :
    target h₀ k U [shift p φ,shift p ψ,shift p ψ] (shift p f) =
      2*at_centre k p (fun x => φ x * chained U ψ (chained U ψ (pot U f)) x) +
      2*at_centre k p (fun x => ψ x * chained U φ (chained U ψ (pot U f)) x) +
      2*at_centre k p (fun x => ψ x * chained U ψ (chained U φ (pot U f)) x) := by
  rw [target_cons,perm_three]
  have h (a b c : Space → ℝ) := ordered_shift U k a [b,c] f p
  simp only [tail_cons,tail_nil,List.map_cons,List.map_nil] at h
  rw [h φ ψ ψ,h ψ φ ψ,h ψ ψ φ]
  change _ + _ + _ + at_centre k p (fun x => φ x * chained U ψ (chained U ψ (pot U f)) x) + _ + _ = _
  unfold chained
  ring

theorem lower_value (l : ℝ) (ω ζ : Space → ℝ) (p : Space) :
    lowerRead (target h₀ k U) l (shift p ω) (shift p ζ) = at_centre h₀ p ω -
      (2+2*l)*at_centre k p (fun x => ζ x * pot U ω x) +
      2*(1+4*l)*at_centre k p (fun x => ζ x * chained U ζ (pot U ω) x) -
      12*l*at_centre k p (fun x => ζ x * chained U ζ (chained U ζ (pot U ω)) x) := by
  rw [lowerRead,target_none,target_one,target_two,target_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
