module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
import Mathlib.Tactic.Linarith

/-! The public law is invariant under every rotation of the frame. The average
over the design therefore moves a cubic turn of the outer points to the
strain, and the two orbits add up to the strain of one component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) {k : ℕ} {M : ℝ} {t : Spacing}
variable {S : LatticeFamily} {Q : FieldLaw 2} {ρ : ℝ} {n : ℕ} {y : Config 2 n}
variable {O : Stress.Tensor} {g₀ : SpinGroup 3}

/-- The turn of the frame as a measurable equivalence of the designs. -/
def actEquiv (g₀ : SpinGroup 3) : Grid.Net.Public H ≃ᵐ Grid.Net.Public H :=
  (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.mulLeft g₀).prodCongr (.refl _))

theorem act_preserving (g₀ : SpinGroup 3) :
    MeasurePreserving (actEquiv H g₀) (Grid.Net.law H).toMeasure (Grid.Net.law H).toMeasure :=
  (MeasurePreserving.id _).prod ((measurePreserving_mul_left (uniformGroup 3).toMeasure g₀).prod
    (MeasurePreserving.id H.law.toMeasure))

/-- The average of the centered readings over the design. -/
def meanValue (S : LatticeFamily) (Q : FieldLaw 2) (k : ℕ) (M : ℝ) (t : Spacing)
    (A : Stress.Tensor) (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  ∫ ω, centered W H S Q k M t A ω l y ∂(Grid.Net.law H).toMeasure

/-- The mean over all frames is covariant. -/
theorem Scene.mean_turn (h : Scene S Q k M t ρ) (hO : Oᵀ * O = 1) (A : Stress.Tensor)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) :
    meanValue W H S Q k M t (O * A * Oᵀ) l (fun i => O *ᵥ y i) = meanValue W H S Q k M t A l y ∧
    (Integrable (fun ω => centered W H S Q k M t A ω l y) (Grid.Net.law H).toMeasure →
      Integrable (fun ω => centered W H S Q k M t (O * A * Oᵀ) ω l (fun i => O *ᵥ y i))
        (Grid.Net.law H).toMeasure) := by
  obtain ⟨g₀,h₀⟩ := Grid.Cube.exists_frame O hO
  have he (ω : Grid.Net.Public H) := h.centered_turn W H hO h₀ A ω l hy hy'
  have hp := act_preserving H g₀
  constructor
  · unfold meanValue
    rw [← hp.integral_comp' (fun ω => centered W H S Q k M t (O * A * Oᵀ) ω l fun i => O *ᵥ y i)]
    exact integral_congr_ae (.of_forall he)
  · intro hi
    refine (hp.integrable_comp_emb (actEquiv H g₀).measurableEmbedding).mp ?_
    exact hi.congr (.of_forall fun ω => (he ω).symm)

theorem corner (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (y : Point 2) :
    cubeMatrix π s *ᵥ turnPoint π.symm (s ∘ π.symm) y = y := by
  have hd (b : Bool) : (direction b : ℝ) * direction b = 1 := by cases b <;> simp [direction]
  funext i
  simp only [cubeMatrix,mulVec,dotProduct,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,turnPoint,Function.comp_apply,Equiv.symm_apply_apply]
  rw [← mul_assoc,hd,one_mul]

theorem Scene.mean_orbit (h : Scene S Q k M t ρ) (p : Part) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) :
    meanValue W H S Q k M t (polarization p) l (turnPoint π.symm (s ∘ π.symm) ∘ y) =
      meanValue W H S Q k M t (orbit p π s) l y ∧
    Integrable (fun ω => centered W H S Q k M t (orbit p π s) ω l y)
      (Grid.Net.law H).toMeasure := by
  have hz : (fun i => cubeMatrix π s *ᵥ (turnPoint π.symm (s ∘ π.symm) ∘ y) i) = y :=
    funext fun i => corner π s (y i)
  have hy₁ := hy.turn π.symm (s ∘ π.symm)
  have hm := h.mean_turn W H (Chain.cube_ortho π s) (polarization p) l hy₁ (by rw [hz]; exact hy)
  rw [hz] at hm
  exact ⟨hm.1.symm,hm.2 (h.average W H p l hy₁).1⟩

theorem Scene.mean_part (h : Scene S Q k M t ρ) (p : Part) (i j : Fin 3) (l : Fin n → Fin 2)
    (hy : Apart (2*ρ) y) : meanValue W H S Q k M t (part p i j) l y =
      projectCoefficient p * ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        orbit p π s i j * meanValue W H S Q k M t (orbit p π s) l y ∧
    Integrable (fun ω => centered W H S Q k M t (part p i j) ω l y)
      (Grid.Net.law H).toMeasure := by
  have hf (ω : Grid.Net.Public H) : centered W H S Q k M t (part p i j) ω l y =
      projectCoefficient p * ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        orbit p π s i j * centered W H S Q k M t (orbit p π s) ω l y := by
    change h.form W H ω l hy (part p i j) = projectCoefficient p *
      ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        orbit p π s i j * h.form W H ω l hy (orbit p π s)
    simp only [part,map_smul,map_sum,smul_eq_mul]
  have hi (π s) := ((h.mean_orbit W H p π s l hy).2.const_mul (orbit p π s i j))
  have hs (π) := integrable_finsetSum (Finset.univ : Finset (Fin 3 → Bool)) fun s _ => hi π s
  have hπ := integrable_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin 3))) fun π _ => hs π
  refine ⟨?_,(hπ.const_mul (projectCoefficient p)).congr (.of_forall fun ω => (hf ω).symm)⟩
  unfold meanValue
  simp only [hf]
  rw [integral_const_mul,integral_finsetSum _ fun π _ => hs π]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  rw [integral_finsetSum _ fun s _ => hi π s]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- One component of the tensor is the mean reading of its strain. -/
theorem Scene.mean_strain (h : Scene S Q k M t ρ) (i j : Fin 3) (l : Fin n → Fin 2)
    (hy : Apart (2*ρ) y) : meanValue W H S Q k M t (strain i j) l y =
      meanValue W H S Q k M t (part .diagonal i j) l y +
        meanValue W H S Q k M t (part .shear i j) l y ∧
    Integrable (fun ω => centered W H S Q k M t (strain i j) ω l y)
      (Grid.Net.law H).toMeasure := by
  have hf (ω : Grid.Net.Public H) : centered W H S Q k M t (strain i j) ω l y =
      centered W H S Q k M t (part .diagonal i j) ω l y +
        centered W H S Q k M t (part .shear i j) ω l y :=
    map_add (h.form W H ω l hy) (part .diagonal i j) (part .shear i j)
  have h₁ := (h.mean_part W H .diagonal i j l hy).2
  have h₂ := (h.mean_part W H .shear i j l hy).2
  refine ⟨?_,(h₁.add h₂).congr (.of_forall fun ω => (hf ω).symm)⟩
  unfold meanValue
  simp only [hf]
  exact integral_add h₁ h₂

/-- The mean readings of all components form a covariant tensor. -/
theorem Scene.mean_covariant (h : Scene S Q k M t ρ) (hO : Oᵀ * O = 1) (i j : Fin 3)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) :
    meanValue W H S Q k M t (strain i j) l (fun i => O *ᵥ y i) =
      ∑ a, ∑ b, O i a * O j b * meanValue W H S Q k M t (strain a b) l y := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have he : O * (Oᵀ * strain i j * O) * Oᵀ = strain i j := by
    rw [Matrix.mul_assoc Oᵀ,← Matrix.mul_assoc O,hO',Matrix.one_mul,Matrix.mul_assoc,hO',
      Matrix.mul_one]
  have h₁ := (h.mean_turn W H hO (Oᵀ * strain i j * O) l hy hy').1
  rw [he] at h₁
  rw [h₁,strain_turn hO]
  have hf (ω : Grid.Net.Public H) :
      centered W H S Q k M t (∑ a, ∑ b, (O i a * O j b) • strain a b) ω l y =
        ∑ a, ∑ b, O i a * O j b * centered W H S Q k M t (strain a b) ω l y := by
    change h.form W H ω l hy _ = ∑ a, ∑ b, O i a * O j b * h.form W H ω l hy (strain a b)
    simp only [map_sum,map_smul,smul_eq_mul]
  have hi (a b) := (h.mean_strain W H a b l hy).2.const_mul (O i a * O j b)
  have hs (a) := integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ => hi a b
  unfold meanValue
  simp only [hf]
  rw [integral_finsetSum _ fun a _ => hs a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
