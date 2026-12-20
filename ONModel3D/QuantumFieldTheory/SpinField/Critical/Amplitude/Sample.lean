module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Coordinate

/-! Samples of the finite DLR update, parametrized by projections,
squared amplitudes and the two signs at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

open Replacement (abs_signAt signAt)

variable (h : i ≠ j) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j)
  (t : ↥Λ → I) (b c : Assignment Λ)

def extend (τ : SpinConfiguration N) (U : ↥Λ → Disc i j) (x : Site) : Disc i j :=
  if hx : x ∈ Λ then U ⟨x,hx⟩ else pr i j τ x

def pattern (h : i ≠ j) (U : ↥Λ → Disc i j) (t : ↥Λ → I) (b c : Assignment Λ) : Pattern N Λ :=
  Charge.joined (↥Λ) h (U,direction t b c)

def sample (h : i ≠ j) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j)
    (t : ↥Λ → I) (b c : Assignment Λ) : SpinConfiguration N :=
  fillRegion Λ τ (pattern h U t b c)

theorem continuous_pattern : Continuous (fun t => pattern h U t b c) :=
  (Charge.continuous_joined (↥Λ) h).comp
    (continuous_const.prodMk (continuous_direction b c))

theorem continuous_sample : Continuous (fun t => sample h τ U t b c) :=
  (continuous_fill Λ τ).comp (continuous_pattern h U b c)

theorem sample_out {x : Site} (hx : x ∉ Λ) : sample h τ U t b c x = τ x :=
  dite_eq_right hx

theorem sample_in {x : Site} (hx : x ∈ Λ) :
    sample h τ U t b c x = joinSpin h (U ⟨x,hx⟩,direction t b c ⟨x,hx⟩) :=
  dite_eq_left hx

theorem pr_sample : pr i j (sample h τ U t b c) = extend τ U := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [pr,sample_in _ _ _ _ _ _ hx,Charge.spinProj_joinSpin,extend,dite_eq_left hx]
  · simp only [pr,sample_out _ _ _ _ _ _ hx,extend,dite_eq_right hx]

theorem first_join (W : Disc i j) (z : Circle) :
    (joinSpin h (W,z)).val i = discRadius W * (z : ℂ).re := by
  simpa [Charge.coord] using congrArg Complex.re (Charge.coord_joinSpin h W z)

theorem second_join (W : Disc i j) (z : Circle) :
    (joinSpin h (W,z)).val j = discRadius W * (z : ℂ).im := by
  simpa [Charge.coord] using congrArg Complex.im (Charge.coord_joinSpin h W z)

theorem first_sample :
    coordinate i (sample h τ U t b c) =
      value (profile (length (extend τ U)) (coordinate i τ) t) b := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [coordinate,sample_in _ _ _ _ _ _ hx,first_join]
    simp only [value,profile_in _ _ _ hx,
      length,extend,dite_eq_left hx,signAt,direction,signedCoordinate,mul_assoc]
  · simp only [coordinate,sample_out _ _ _ _ _ _ hx,value,profile_out _ _ _ hx,signAt,
      dite_eq_right hx,mul_one]

theorem second_sample :
    coordinate j (sample h τ U t b c) =
      value (profile (length (extend τ U)) (coordinate j τ) (otherBlock t)) c := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [coordinate,sample_in _ _ _ _ _ _ hx,second_join]
    simp only [value,profile_in _ _ _ hx,
      length,extend,dite_eq_left hx,signAt,direction,signedCoordinate,mul_assoc]
  · simp only [coordinate,sample_out _ _ _ _ _ _ hx,value,profile_out _ _ _ hx,signAt,
      dite_eq_right hx,mul_one]

theorem square_sample (x : ↥Λ) :
    square i (sample h τ U t b c) x.val = scaled (extend τ U) t x := by
  apply Subtype.ext
  change coordinate i (sample h τ U t b c) x.val ^ 2 = length (extend τ U) x.val ^ 2 * (t x).val
  rw [first_sample,value,profile_in _ _ _ x.property,mul_pow,← sq_abs (signAt b _),abs_signAt,
    one_pow,mul_one,mul_pow,radius,Real.sq_sqrt (t x).property.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
