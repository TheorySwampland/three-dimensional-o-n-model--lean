module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chart

/-! Measurable representatives are taken separately for each word.
Use the established density uniqueness and plane-rotation generation
lemmas at any prescribed choice of words. No permutation may change
the order of the coordinates without changing the labels as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationTestCLM rotationTestCLM_invariant_of_planeRotation_on rotationTestCLM_compact_separated
    planeRotation planeRotation_orthogonal planeConfigRotation measurePreserving_planeConfigRotation)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {n : ℕ} {K : Kernel N}

theorem Represents.quarter (hd : Represents M K) (h : JointConvergence ν a M L)
    (hc : HasCubicSymmetry ν) (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ x ∂volume, K n l (planeConfigRotation i j hij (Real.pi/2) x) = K n l x := by
  have he := (hd (throughWord l)).ae_rotation_invariant n (planeRotation i j (Real.pi/2))
    (planeRotation_orthogonal hij _) (fun g _ _ => quarter_turn h hc _ i j hij g)
  simpa only [throughWord_self,planeConfigRotation] using he

theorem ChartDensity.quarter (hd : ChartDensity M K) (h : JointConvergence ν a M L)
    (hc : HasCubicSymmetry ν) (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j)
    {x : Config 2 n} (hx : x ∈ chart n) (hy : planeConfigRotation i j hij (Real.pi/2) x ∈ chart n) :
    K n l (planeConfigRotation i j hij (Real.pi/2) x) = K n l x :=
  chart_eq_of_ae (hd.continuous n l) (planeConfigRotation i j hij _).continuous
    (hd.represents.quarter h hc l i j hij) hx hy

theorem Represents.separated_of_plane (hd : Represents M K) (h : JointConvergence ν a M L)
    (hs : IsSpinSymmetric ν) (hplane : ∀ k, Even k → PlaneInvariant K k) :
    SeparatedRotations M := by
  intro n l Q hQ hdet f hcomp hsep
  let u := throughWord l
  have hul : u n = l := throughWord_self l
  let P (k : ℕ) (g : Test 2 k) := HasCompactSupport ⇑g ∧
    Disjoint (tsupport ⇑g) (coincidenceLocus 2 k)
  rw [← hul]
  refine rotationTestCLM_invariant_of_planeRotation_on (fun k => M k (u k)) P
    (fun _ A hA _ hg => rotationTestCLM_compact_separated A hA hg.1 hg.2)
    ?_ n Q hQ hdet f ⟨hcomp,hsep⟩
  intro i j hij θ k g hg
  rcases Nat.even_or_odd k with he | ho
  · exact (hd u).rotation_invariant_of_ae k (planeRotation i j θ)
      (planeRotation_orthogonal hij _) ((hplane k he).ae (u k) i j hij θ) g hg.1 hg.2
  · exact (odd_zero h hs ho _ _).trans (odd_zero h hs ho _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
