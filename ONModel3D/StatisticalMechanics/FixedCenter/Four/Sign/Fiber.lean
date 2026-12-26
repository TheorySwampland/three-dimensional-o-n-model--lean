module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor
import Mathlib.Tactic

/-! Conditional averages at fixed amplitudes are finite sums. Their
second moment is the quadratic form in the signed pair readings. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor

open MeasureTheory QuantumFieldTheory.SpinField.OrderedPhase.Radial
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] (S : Rotor V E)

abbrev Fiber (V : Type) := (V → Bool) × (V → Bool)

def priorSign (V : Type) [Fintype V] : Measure (Fiber V) :=
  (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set Bool)).prod
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set Bool))

instance (V : Type) [Fintype V] : IsProbabilityMeasure (priorSign V) := by
  unfold priorSign
  infer_instance

def config (w : V → I) (z : Fiber V) : V → Coords := sample signs signs w z.1 z.2

def ampMass := S.network.mass signs signs

theorem ampMass_pos (w : V → I) : 0 < S.ampMass w :=
  (S.network.mass_partition signs signs).pos w

theorem continuous_ampMass : Continuous S.ampMass :=
  (S.network.mass_partition signs signs).continuous

def kernel (w : V → I) (z : Fiber V) : ℝ :=
  S.network.boltzmann (config w z) / S.ampMass w

theorem kernel_nonneg (w : V → I) (z : Fiber V) : 0 ≤ S.kernel w z :=
  div_nonneg (Real.exp_pos _).le (S.ampMass_pos _).le

theorem atAmp_eq (F : (V → Coords) → ℝ) (w : V → I) :
    S.atAmp F w = ∫ z, F (config w z) * S.kernel w z ∂priorSign V := by
  classical
  let G (z : Fiber V) := F (config w z) * S.network.boltzmann (config w z)
  have hi : Integrable G (priorSign V) := Integrable.of_finite
  calc
    _ = (∫ z, G z ∂priorSign V) / S.ampMass w := by
      rw [eq_div_iff (S.ampMass_pos _).ne']
      exact (S.network.conditional_mul_mass signs signs F w).trans (integral_prod G hi).symm
    _ = _ := by simp only [G, kernel, ← mul_div_assoc, integral_div]

variable {F G : (V → Coords) → ℝ}

theorem atAmp_mono (w : V → I) (h : ∀ z, F (config w z) ≤ G (config w z)) :
    S.atAmp F w ≤ S.atAmp G w := by
  classical
  rw [atAmp_eq, atAmp_eq]
  exact integral_mono Integrable.of_finite Integrable.of_finite
    fun z => mul_le_mul_of_nonneg_right (h z) (S.kernel_nonneg w z)

theorem atAmp_const (w : V → I) (r : ℝ) : S.atAmp (fun _ => r) w = r :=
  S.network.conditional_const signs signs w r

theorem atAmp_add (F G : (V → Coords) → ℝ) (w : V → I) :
    S.atAmp (fun z => F z + G z) w = S.atAmp F w + S.atAmp G w := by
  classical
  simp only [atAmp_eq, add_mul]
  exact integral_add Integrable.of_finite Integrable.of_finite

theorem atAmp_mul (r : ℝ) (F : (V → Coords) → ℝ) (w : V → I) :
    S.atAmp (fun z => r * F z) w = r * S.atAmp F w := by
  simp only [atAmp_eq, mul_assoc, integral_const_mul]

theorem atAmp_sum {ι : Type} [Fintype ι] (F : ι → (V → Coords) → ℝ) (w : V → I) :
    S.atAmp (fun z => ∑ i, F i z) w = ∑ i, S.atAmp (F i) w := by
  classical
  simp only [atAmp_eq, Finset.sum_mul]
  exact integral_finsetSum _ fun _ _ => Integrable.of_finite

def linear (c : V → ℝ) (z : V → Coords) := ∑ i, c i * spin i z

theorem continuous_linear (c : V → ℝ) : Continuous (linear c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_spin i)

omit [Fintype V] in
theorem left_eq (i k : V) (w : V → I) (z : Fiber V) :
    left i k (config w z) = spin i (config w z) * spin k (config w z) := by
  simp [left, spin, config, sample, assemble, signs, signDir, pair]

theorem atAmp_sq (c : V → ℝ) (w : V → I) :
    S.atAmp (fun z => linear c z ^ 2) w = ∑ i, ∑ k, c i * c k * S.Q i k w := by
  let f (i k : V) (z : V → Coords) := c i * c k * left i k z
  have he (z : Fiber V) : linear c (config w z) ^ 2 = ∑ i, ∑ k, f i k (config w z) := by
    rw [show (∑ i, ∑ k, f i k (config w z)) = _ from Finset.sum_comm]
    simp only [linear, sq, Finset.sum_mul, Finset.mul_sum, f, left_eq, mul_mul_mul_comm]
  have h := le_antisymm
    (S.atAmp_mono (F := fun z => linear c z ^ 2) (G := fun z => ∑ i, ∑ k, f i k z)
      w fun z => (he z).le) (S.atAmp_mono w fun z => (he z).ge)
  rw [h, atAmp_sum _ (fun i z => ∑ k, f i k z)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [atAmp_sum _ (f i)]
    exact Finset.sum_congr rfl fun k _ => S.atAmp_mul _ _ w

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor
