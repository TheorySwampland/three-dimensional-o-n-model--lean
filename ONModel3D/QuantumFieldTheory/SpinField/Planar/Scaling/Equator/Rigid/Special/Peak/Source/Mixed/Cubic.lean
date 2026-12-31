module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! Exact translations and signed permutations of any mixture
of scalar and magnetic marks. The magnetic color is held fixed
when applying the spatial permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open Selection.Observation.Estimate.Single (spin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A : Observable}
    {t : ℝ} {X : Fin n → Observable}

def lattice (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :=
  signedPermutation p (Stress.direction ∘ b)

def cube (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (x : Point 2) : Point 2 :=
  fun i => Stress.direction (b i) * x (p i)

theorem lattice_add (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (x y : Site) :
    lattice p b (x + y) = lattice p b x + lattice p b y := by
  funext i
  simp [lattice, signedPermutation, mul_add]

theorem cube_injective (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    Function.Injective (cube p b) := by
  intro x y he
  funext i
  have h := congrFun he (p.symm i)
  cases h₁ : b (p.symm i) <;> simpa [cube, h₁, Stress.direction] using h

theorem cube_continuous (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    Continuous (cube p b) := by
  unfold cube
  fun_prop

theorem lattice_at (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (a : Spacing) (x : Site) :
    Stress.position a (lattice p b x) = cube p b (Stress.position a x) := by
  funext i
  simp only [Stress.position, lattice, signedPermutation, Function.comp_apply, cube,
    Int.cast_mul, mul_left_comm]

theorem slot_bounded (h : IsBoundedObservable A) (s : Symbol) :
    IsBoundedObservable (slot ν t A s) := by
  cases s with
  | none => exact h
  | some k => exact magnetic_bounded ..

theorem slot_cubic (h : WallFilter.Scalar A) (s : Symbol) (σ : SpinConfiguration 2)
    (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    slot ν t A s (σ ∘ lattice p b) = slot ν t A s σ := by
  cases s with
  | none => exact h.cubic σ p b
  | some k =>
    have hz : lattice p b 0 = 0 := by funext i; simp [lattice, signedPermutation]
    simp [slot, magnetic, spin, hz]

theorem product_translate (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ i, IsBoundedObservable (X i)) (w : Site) (x : Fin n → Site) :
    Transfer.productWord ν X (fun i => w + x i) = Transfer.productWord ν X x := by
  have ht := integral_translate hν w (Transfer.group_bounded h x Finset.univ).1
  refine Eq.trans ?_ ht
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  exact congrArg (X i) (funext fun j => congrArg σ (add_assoc w (x i) j))

theorem product_cubic (hν : IsFreeBoundaryState betaChi ν)
    (hA : IsBoundedObservable A) (h : WallFilter.Scalar A)
    (v : Fin n → Symbol) (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (x : Fin n → Site) :
    Transfer.productWord ν (fun i => slot ν t A (v i)) (lattice p b ∘ x) =
      Transfer.productWord ν (fun i => slot ν t A (v i)) x := by
  have hX (i : Fin n) : IsBoundedObservable (slot ν t A (v i)) := slot_bounded hA _
  have hc := integral_signedPermutation (Threshold.reflected hν).1.cubic p b
    (Transfer.group_bounded hX x Finset.univ).1
  refine Eq.trans ?_ hc
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  have he : moveSpin (x i) (σ ∘ lattice p b) = moveSpin (lattice p b (x i)) σ ∘ lattice p b :=
    funext fun j => congrArg σ (lattice_add p b _ _)
  exact Eq.trans (slot_cubic h (v i) (moveSpin _ σ) p b).symm
    (congrArg _ he.symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
