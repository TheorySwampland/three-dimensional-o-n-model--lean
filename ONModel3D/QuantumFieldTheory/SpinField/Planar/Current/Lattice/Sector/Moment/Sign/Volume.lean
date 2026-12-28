module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Sample.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed

/-!
# Readings odd in each color at two separated ends

Under the free law of a finite volume, the product of two bounded readings
which change sign under both color reflections costs one crossing for each
color, that is the square of the one-color response.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign

open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Band.Sign
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology
open Critical.Amplitude (coords)
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Arm.Band

/-- Each of the two color reflections changes the sign. -/
def Crossed (X : Observable) : Prop :=
  ∀ (e : Fin 2 → Bool) (σ τ : SpinConfiguration 2),
    (∀ (x : Site) (i : Fin 2), (τ x).val i = if e i then -(σ x).val i else (σ x).val i) →
    X τ = (if e 0 then -1 else 1) * (if e 1 then -1 else 1) * X σ

variable {X Y : Observable}

theorem Crossed.on (hX : Crossed X) {S : Set Site} (hs : DependsOn X S) (e : Fin 2 → Bool)
    (σ τ : SpinConfiguration 2)
    (h : ∀ x ∈ S, ∀ i, (τ x).val i = if e i then -(σ x).val i else (σ x).val i) :
    X τ = (if e 0 then -1 else 1) * (if e 1 then -1 else 1) * X σ := by
  have he : X τ = X (rotateConfig (Fold.signs e) σ) := hs fun x hx => Subtype.ext (by
    ext i
    exact (h x hx i).trans (Fold.signs_apply e _ _).symm)
  rw [he]
  exact hX e _ _ fun _ i => Fold.signs_apply e _ i

variable {Ω S T : Finset Site} {δ M N : ℝ}

/-- The pattern u with the signs σ and τ of its two components. -/
def turn (u : Pattern 2 Ω) (σ τ : ↥Ω → Bool) : Pattern 2 Ω :=
  signAction (fun v => adjustSign ((u v).val 0) (σ v)) (fun v => adjustSign ((u v).val 1) (τ v)) u

theorem turn_first (u : Pattern 2 Ω) (σ τ : ↥Ω → Bool) (v : ↥Ω) :
    (turn u σ τ v).val 0 = radius (squaredField u) v * sign (σ v) := by
  rw [radius_squaredField, adjustSign_apply]
  exact planarSigns_first _ _ _

theorem turn_second (u : Pattern 2 Ω) (σ τ : ↥Ω → Bool) (v : ↥Ω) :
    (turn u σ τ v).val 1 = radius (otherBlock (squaredField u)) v * sign (τ v) := by
  rw [radius_otherField, adjustSign_apply]
  exact planarSigns_second _ _ _

/-- One Ising weight for each color. -/
def signs (u : Pattern 2 Ω) (σ τ : ↥Ω → Bool) : ℝ :=
  boltzmann Finset.univ (bondPower (Angle.start Ω) (Angle.stop Ω))
      (bondStrength (Angle.start Ω) (Angle.stop Ω) (fun _ => betaChi) (squaredField u)) σ *
    boltzmann Finset.univ (bondPower (Angle.start Ω) (Angle.stop Ω))
      (bondStrength (Angle.start Ω) (Angle.stop Ω) (fun _ => betaChi)
        (otherBlock (squaredField u))) τ

theorem turn_weight (u : Pattern 2 Ω) (σ τ : ↥Ω → Bool) :
    ONModel3D.weight betaChi Ω 0 (turn u σ τ) = signs u σ τ := by
  rw [signs, ← signWeight_eq, ← signWeight_eq, Stress.Fixed.Gap.Arm.Band.Sign.Sample.free_weight,
    Fintype.prod_prod_type, Fin.prod_univ_two, signWeight, signWeight, Real.exp_sum, Real.exp_sum]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · exact congrArg (fun t => Real.exp (betaChi * t))
      (congrArg₂ (· * ·) (turn_first u σ τ _) (turn_first u σ τ _))
  · exact congrArg (fun t => Real.exp (betaChi * t))
      (congrArg₂ (· * ·) (turn_second u σ τ _) (turn_second u σ τ _))

/-- Averaging over all signs leaves an integral unchanged. -/
theorem spread {H : Pattern 2 Ω → ℝ} (hH : Integrable H (reference 2 Ω)) :
    (Fintype.card (↥Ω → Bool) : ℝ) * (Fintype.card (↥Ω → Bool) * ∫ u, H u ∂reference 2 Ω) =
      ∫ u, ∑ σ, ∑ τ, H (turn u σ τ) ∂reference 2 Ω := by
  have hp (σ τ : ↥Ω → Bool) : MeasurePreserving (signAction σ τ) (reference 2 Ω) (reference 2 Ω) :=
    signAction_preserving σ τ
  have he (u : Pattern 2 Ω) : (∑ σ, ∑ τ, H (turn u σ τ)) = ∑ σ, ∑ τ, H (signAction σ τ u) := by
    let e₀ := Equiv.piCongrRight fun v => adjustSign ((u v).val 0)
    let e₁ := Equiv.piCongrRight fun v => adjustSign ((u v).val 1)
    exact (Finset.sum_congr rfl fun σ _ => Equiv.sum_comp e₁
      (fun τ => H (signAction (e₀ σ) τ u))).trans
        (Equiv.sum_comp e₀ (fun σ => ∑ τ, H (signAction σ τ u)))
  have hi (σ τ : ↥Ω → Bool) : Integrable (fun u => H (signAction σ τ u)) (reference 2 Ω) :=
    (hp σ τ).integrable_comp_of_integrable hH
  have hv (σ τ : ↥Ω → Bool) : (∫ u, H (signAction σ τ u) ∂reference 2 Ω) =
      ∫ u, H u ∂reference 2 Ω :=
    (hp σ τ).integral_comp (signAction σ τ).measurableEmbedding H
  simp only [he]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi σ τ]
  simp only [integral_finsetSum _ fun τ _ => hi _ τ, hv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

private theorem multiply_sign (a b : Bool) : sign (!(Bool.xor a b)) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, Bool.xor]

/-- Readings at one end follow the collapsed sign of each color. -/
theorem Crossed.collapse (hX : Crossed X) (hs : DependsOn X (S : Set Site)) (hS : S ⊆ Ω)
    {π : ↥Ω → ↥Ω} {a : ↥Ω} (hπ : ∀ v, v.val ∈ S → π v = a) (u : Pattern 2 Ω)
    (η ζ σ τ : ↥Ω → Bool) :
    X (fillRegion Ω (exterior 0) (turn u (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ))) =
      sign (η a) * sign (ζ a) * X (fillRegion Ω (exterior 0) (turn u σ τ)) := by
  have he (b : Bool) : (if (!b) = true then (-1 : ℝ) else 1) = sign b := by
    cases b <;> simp [sign]
  have hh := hX.on hs ![!(η a), !(ζ a)] (fillRegion Ω (exterior 0) (turn u σ τ))
    (fillRegion Ω (exterior 0) (turn u (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ))) (by
      intro x hx i
      have hx' : x ∈ Ω := hS hx
      have hp : π ⟨x, hx'⟩ = a := hπ _ hx
      simp only [fillRegion, dite_eq_left hx']
      fin_cases i
      · change (turn u _ _ ⟨x, hx'⟩).val 0 = if (!(η a)) = true then
          -(turn u σ τ ⟨x, hx'⟩).val 0 else (turn u σ τ ⟨x, hx'⟩).val 0
        rw [turn_first, turn_first, multiplySpins, multiply_sign, Function.comp_apply, hp]
        cases η a <;> cases σ ⟨x, hx'⟩ <;> simp [sign]
      · change (turn u _ _ ⟨x, hx'⟩).val 1 = if (!(ζ a)) = true then
          -(turn u σ τ ⟨x, hx'⟩).val 1 else (turn u σ τ ⟨x, hx'⟩).val 1
        rw [turn_second, turn_second, multiplySpins, multiply_sign, Function.comp_apply, hp]
        cases ζ a <;> cases τ ⟨x, hx'⟩ <;> simp [sign])
  exact hh.trans (congrArg (· * _) (congrArg₂ (· * ·) (he (η a)) (he (ζ a))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign
end
