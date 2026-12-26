module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Normalize
public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Result

/-! Recover mixed observations with their full mass from normalized periodic finite-mode limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Mehler (Label)
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ} {S : Finset Label}

open FixedCenter.Four
open Truncation (Space)
open scoped ENNReal

/-- Fixed frequency marginals of a genuine zero-field periodic sample.
The first layer determines the frame and the second is at time rL/2. -/
def FiniteLaw (N : ℕ+) (β ρ A : ℝ) (r R M : ℕ) [NeZero M] : Prop :=
  ∀ (S : Finset Label) (f : Reading.Full N S →ᵇ ℝ),
    Tendsto (fun L : ℕ+ => ∫ p, f (Reading.Z S A (sample r p))
      ∂prism N L β (M*L.val)) widths
      (𝓝 (∫ z, f (Observe.embed z) ∂model N S ρ r R))

def LowModes (N : ℕ+) (β ρ A : ℝ) : Prop :=
  ∀ r R M : ℕ, ∀ [NeZero M], 0 < r → r ≤ R → r + R = 2*M → FiniteLaw N β ρ A r R M

theorem FiniteLaw.weak [NeZero M] (h : FiniteLaw N β ρ A r R M) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hA : Shape.Asymptotic N β ρ) (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2*M) :
    Observe.Weak N β ρ A r R := by
  intro S f
  have := Reading.borel_full N S
  rw [normalized hρ hr hR hM (fun p => f (Observe.embed p))]
  refine ((flux_limit hA hβ hρ hr hR hM).mul (h S f)).congr' ?_
  filter_upwards [Shape.even] with L hL
  have hm : Measurable fun z : Layer N L × Layer N L => f (Reading.Z S A z) :=
    f.continuous.measurable.comp (Reading.measurable_Z N L S A)
  exact (integral_read hβ hL hr hR hM (n := M*L.val) rfl hm).symm

theorem LowModes.readings (h : LowModes N β ρ A) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hA : Shape.Asymptotic N β ρ) : Truncation.Readings N β ρ A := by
  intro r R M hr hR hM
  have : NeZero M := ⟨(middle_pos hr hM).ne'⟩
  exact (h r R M hr hR hM).weak hβ hρ hA hr (hr.trans_le hR) hM

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
