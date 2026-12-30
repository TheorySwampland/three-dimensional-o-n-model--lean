module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite factor identity with no normalization of the input vectors.
Adding the relative entropy to the entropy of the normalized state,
both weighted by its mass, gives a linear function of the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form

open Filter MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Linear (cost Supported Recovers relative_spectral recovers)
open Corner.Mix (Admissible Together reading_tendsto reading_mono direction_support weight_direction)
open Read.Mix (direction norm_direction value gain)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N F P Q X Y : VonNeumannAlgebra H} {x y u v Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

local notation "R" => Corner.Mix.reading

/-- On a matrix factor this is the expectation of the negative
logarithm of the density of Ω on its support. -/
def expectation (M : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  R M x Ω + ‖x‖^2 * factorEntropy (direction x) M

theorem expectation_eq {n : ℕ} {T : Spectrum M (Fin n)}
    (hm : Factor M) (hd : T.Diagonal Ω) (hx : Supported M x Ω) :
    expectation M x Ω = -∑ i, T.weights x i * Real.log (T.weights Ω i) := by
  by_cases hz : x = 0
  · simp [hz,expectation,Corner.Mix.reading_zero,Spectrum.weights,Ray.weight]
  have he := relative_spectral (norm_direction hz) (direction_support hx) hd hm
  rw [expectation,Corner.Mix.reading,← mul_add,he,mul_neg,Finset.mul_sum]
  simp only [← mul_assoc,weight_direction]

theorem expectation_sum (hm : Factor M) (he : Together M x y u v)
    (hx : Supported M x Ω) (hy : Supported M y Ω)
    (hu : Supported M u Ω) (hv : Supported M v Ω) :
    expectation M x Ω + expectation M y Ω = expectation M u Ω + expectation M v Ω := by
  obtain ⟨_,T,hd⟩ := hm.exists_diagonal Ω
  rw [expectation_eq hm hd hx,expectation_eq hm hd hy,
    expectation_eq hm hd hu,expectation_eq hm hd hv,← neg_add,← neg_add,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  rw [← add_mul,← add_mul]
  exact congrArg (fun t => t * Real.log (T.weights Ω i)) (congrFun (Read.Mix.mass_eq T he) i)

/-- Mutual information with the relative terms in the same joint state. -/
def joint (F P : VonNeumannAlgebra H) (x Ω : H) : ℝ :=
  value F P x + R F x Ω + R P x Ω - R (join F P) x Ω

theorem joint_eq [Nontrivial H] (hf : Factor F) (hp : Factor P) (hd : Apart F P)
    (x Ω : H) :
    joint F P x Ω = expectation F x Ω + expectation P x Ω - expectation (join F P) x Ω := by
  by_cases hx : x = 0
  · simp [hx,joint,expectation,Corner.Mix.reading_zero,Read.Mix.value_zero]
  rw [joint,Read.Mix.value,mutual_eq_entropy (norm_direction hx) hf hp hd]
  unfold expectation
  ring

theorem joint_factor [Nontrivial H] (hf : Factor F) (hp : Factor P) (hd : Apart F P)
    (he : Together (join F P) x y u v)
    (hx : Supported (join F P) x Ω) (hy : Supported (join F P) y Ω)
    (hu : Supported (join F P) u Ω) (hv : Supported (join F P) v Ω) :
    joint F P x Ω + joint F P y Ω = joint F P u Ω + joint F P v Ω := by
  have hh {M : VonNeumannAlgebra H} (hm : Factor M) (hl : M ≤ join F P) :=
    expectation_sum hm (he.mono hl) (hx.mono hl) (hy.mono hl) (hu.mono hl) (hv.mono hl)
  simp only [joint_eq hf hp hd]
  linarith only [hh hf (le_join_left ..),hh hp (le_join_right ..),hh (hf.join_factor hp hd) le_rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Form
