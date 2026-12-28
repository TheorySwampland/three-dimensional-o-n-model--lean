module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Characterization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Face
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
import Mathlib.Tactic.Ring

/-!
# The individual antipodal pairs of a fixed face stencil

The dyad of one face direction reads that pair minus the mean of all
six pairs. Every covariant traceless response vanishes on the mean.
Thus the calibrated coefficient determines each of the six pair readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

theorem Calibrated.dualTensor_cubic_invariant (h : Calibrated ν Δ B z D)
    (c : Part) {X : Observable} (hX : IsScalarProbe X)
    (hi : ∀ π s σ, X (σ ∘ signedPermutation π (direction ∘ s)) = X σ) :
    dualTensor D c X = 0 := by
  let T := dualTensor D c X
  have he (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i j : Fin 3) :
      T i j = (direction (s i) : ℝ) * direction (s j) * T (π i) (π j) := by
    have hrot := h.dualTensor_rotate c hX π s
    simp only [hi π s] at hrot
    exact (congrArg (fun A : Tensor => A i j) hrot).trans (cubeMatrix_conjugate π s T i j)
  have diag (i : Fin 3) : T i i = T 0 0 := by
    simpa [direction] using he (Equiv.swap i 0) (fun _ => true) i i
  have ht : T.trace = 0 := h.dualTensor_trace c hX
  rw [Matrix.trace_fin_three, diag 1, diag 2] at ht
  change T = 0
  ext i j
  change T i j = 0
  by_cases hij : i = j
  · subst j
    rw [diag]
    linarith
  · have hneg := he (Equiv.refl _) (fun k => decide (k ≠ i)) i j
    simp [direction, Ne.symm hij] at hneg
    linarith

namespace Face

/-- One dot product of antipodal spins, with no magnetic multiplier. -/
def observation (m : ℕ) (k : Fin 3) (s : Bool) : Observable :=
  fun σ => pair σ (offset m k s)

/-- The scalar average over the six face directions. -/
def mean (m : ℕ) : Observable :=
  (1 / 6 : ℝ) • ∑ k, ∑ s, observation m k s

/-- Rank-one test in the selected physical unit direction. -/
def dyad (k : Fin 3) (s : Bool) : Tensor :=
  Matrix.vecMulVec (faceDirection k s) (faceDirection k s)

theorem dyad_symm (k : Fin 3) (s : Bool) : (dyad k s).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => mul_comm _ _

theorem observation_scalar (m : ℕ) (k : Fin 3) (s : Bool) :
    IsScalarProbe (observation m k s) := by
  have hc (x : Site) : Continuous (fun σ : SpinConfiguration 2 => (σ x).val) :=
    (continuous_apply x).subtypeVal
  refine ⟨.of_continuous ((hc (offset m k s)).inner (hc (-offset m k s))), ⟨m, ?_⟩, ?_⟩
  · intro σ τ e
    simp only [observation, pair, e _ (offset_mem_box m k s), e _ (neg_offset_mem_box m k s)]
  · intro O σ τ h
    simp only [observation, pair, h, O.inner_map_map]

theorem mean_scalar (m : ℕ) : IsScalarProbe (mean m) :=
  (IsScalarProbe.sum _ (fun k => IsScalarProbe.sum _ (observation_scalar m k) _) _).smul _

theorem mean_invariant (m : ℕ) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (σ : SpinConfiguration 2) :
    mean m (σ ∘ signedPermutation π (direction ∘ s)) = mean m σ := by
  have he (τ : SpinConfiguration 2) (i : Fin 3) :
      (∑ t : Bool, observation m i t τ) = faceSum m τ i := by
    simp [observation, faceSum, even, offset, direction, step, Pi.single_neg, sub_eq_add_neg]
  simp only [mean, Pi.smul_apply, Finset.sum_apply, he, faceSum_cubic,
    Equiv.sum_comp π.symm (faceSum m σ)]

/-- The chosen dyad has weight `5/6` on its own direction and `-1/6`
on each of the other five directions. -/
theorem weight_dyad (k : Fin 3) (s : Bool) (i : Fin 3) (t : Bool) :
    weight (dyad k s) i t = (if i = k then if t = s then 1 else 0 else 0) - 1 / 6 := by
  simp only [weight, dyad, Matrix.trace_fin_three, dyad_entry]
  fin_cases k <;> fin_cases i <;> cases s <;> cases t <;>
    norm_num [axes, QFTInfra.CFT.axis, direction, Pi.single_apply]

theorem template_dyad (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (k : Fin 3) (s : Bool) :
    template Δ B z R (dyad k s) =
      templateScale Δ B z R • (observation R.val k s - mean R.val) := by
  rw [template_eq_face Δ B z R _ (dyad_symm k s)]
  funext σ
  simp only [Pi.smul_apply, Pi.sub_apply, contraction_tensor _ _ _ (dyad_symm k s), weight_dyad]
  simp [mean, observation, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_add]

end Face

/-- Exact finite-width dual coefficient of a single antipodal pair. -/
theorem Calibrated.dualTensor_face (h : Calibrated ν Δ B z D)
    (c : Part) (R : ℕ+) (k : Fin 3) (s : Bool) :
    templateScale Δ B z R • dualTensor D c (Face.observation R.val k s) =
      D.coefficient c (template Δ B z R (polarization c)) • tracelessComponent (Face.dyad k s) c := by
  have he := h.dualTensor_linear c (Face.observation_scalar R.val k s) (Face.mean_scalar R.val)
    (templateScale Δ B z R) (-templateScale Δ B z R)
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Face.template_dyad,
    h.dualTensor_template c R (Face.dyad_symm k s),
    h.dualTensor_cubic_invariant c (Face.mean_scalar R.val) (Face.mean_invariant R.val),
    smul_zero, add_zero] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
