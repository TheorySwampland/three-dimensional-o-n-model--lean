module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tensor of the averaged design converges to the mean readings of the
component strains. Its limit is covariant under all orthogonal maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {M ρ : ℝ} {t : Spacing} {n : ℕ} {y : Config 2 n}

theorem entry_sum {ι : Type*} (s : Finset ι) (b : Length.Band) (z : Spacing)
    {F : ι → SpinConfiguration 2 → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) (l : Fin n → Fin 2)
    (w : Fin n → Site) : entry b z (fun σ => ∑ i ∈ s, F i σ) l w = ∑ i ∈ s, entry b z (F i) l w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entry]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]
    exact entry_add b z (hF i (Finset.mem_insert_self i s))
      (continuous_finsetSum _ fun j hj => hF j (Finset.mem_insert_of_mem hj)) l w

variable (d : Design)

/-- The mean readings of the design d at one physical size. -/
def designMean (S : LatticeFamily) (Q : FieldLaw 2) (M : ℝ) (t : Spacing) (A : Stress.Tensor)
    (l : Fin n → Fin 2) (y : Config 2 n) : ℝ :=
  ∑ q : Fin n → Fin 2, averageCoefficient l q *
    meanValue (Grid.Window.standard d.k d.hk) (Grid.heights d.k d.height) S Q d.k M t A q y

private theorem lift_continuous_component {X : Observable} (hX : Continuous X) (p : Part)
    (i j : Fin 3) : Continuous fun σ => Grid.lift p X σ i j := by
  have hI : Continuous (internalAverage X) := continuous_internal hX
  have hs (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Continuous fun σ : SpinConfiguration 2 =>
      internalAverage X (σ ∘ signedPermutation π (direction ∘ s)) :=
    hI.comp (continuous_pi fun x => continuous_apply _)
  simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun π _ => continuous_finsetSum _ fun s _ =>
    (hs π s).mul continuous_const)

private theorem turned_limit (h : Scene S Q d.k M t ρ) (p : Part) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (q : Fin n → Fin 2) (hy : Apart (2*ρ) y) (r : NetRow S Q y t) :
    Tendsto (fun j => entry (r.b j) (r.z j) (d.average M p (r.b j) (r.ℓ j)) q
      (signedPermutation π.symm (direction ∘ (s ∘ π.symm)) ∘ r.w j)) atTop
        (𝓝 (meanValue (Grid.Window.standard d.k d.hk) (Grid.heights d.k d.height) S Q d.k M t
          (orbit p π s) q y)) := by
  rw [← (h.mean_orbit _ _ p π s q hy).1]
  let r' : NetRow S Q (turnPoint π.symm (s ∘ π.symm) ∘ y) t := {
    b := r.b, a := r.a, z := r.z, real := r.real, ℓ := r.ℓ, exact := r.exact
    w := fun j => signedPermutation π.symm (direction ∘ (s ∘ π.symm)) ∘ r.w j
    near := by
      have h : Continuous fun v : Config 2 n => turnPoint π.symm (s ∘ π.symm) ∘ v :=
        continuous_pi fun i => (turnPoint_continuous _ _).comp (continuous_apply i)
      refine ((h.tendsto y).comp r.near).congr fun j => ?_
      funext i
      exact (Read.position_turn (r.a j) π.symm (s ∘ π.symm) (r.w j i)).symm }
  exact (h.average _ _ p q (hy.turn π.symm (s ∘ π.symm))).2 r'

private theorem part_limit (h : Scene S Q d.k M t ρ) (p : Part) (i j : Fin 3)
    (l : Fin n → Fin 2) (hy : Apart (2*ρ) y) (r : NetRow S Q y t) :
    Tendsto (fun m => entry (r.b m) (r.z m)
      (fun σ => Grid.lift p (d.average M p (r.b m) (r.ℓ m)) σ i j) l (r.w m)) atTop
        (𝓝 (designMean d S Q M t (part p i j) l y)) := by
  have hm (q : Fin n → Fin 2) := (h.mean_part (Grid.Window.standard d.k d.hk)
    (Grid.heights d.k d.height) p i j q hy).1
  have he : designMean d S Q M t (part p i j) l y = projectCoefficient p *
      ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool, orbit p π s i j *
        ∑ q : Fin n → Fin 2, averageCoefficient l q * meanValue (Grid.Window.standard d.k d.hk)
          (Grid.heights d.k d.height) S Q d.k M t (orbit p π s) q y := by
    simp only [designMean,hm,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
  rw [he]
  have hl := (tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin 3))) fun π _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3 → Bool)) fun s _ =>
      (tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin 2)) fun q _ =>
        (turned_limit d h p π s q hy r).const_mul (averageCoefficient l q)).const_mul
          (orbit p π s i j)).const_mul (projectCoefficient p)
  refine hl.congr' (r.exact.mono fun m hr => ?_)
  have hℓ : 0 < r.ℓ m := by
    have : 0 < (r.a m).val * r.ℓ m := by rw [hr]; exact t.property
    exact (mul_pos_iff_of_pos_left (r.a m).property).mp this
  have hX : Continuous (d.average M p (r.b m) (r.ℓ m)) := d.average_continuous h.depth p _ hℓ
  have hI : Continuous (internalAverage (d.average M p (r.b m) (r.ℓ m))) := continuous_internal hX
  have hc (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Continuous fun σ : SpinConfiguration 2 =>
      orbit p π s i j * internalAverage (d.average M p (r.b m) (r.ℓ m))
        (σ ∘ signedPermutation π (direction ∘ s)) :=
    continuous_const.mul (hI.comp (continuous_pi fun x => continuous_apply _))
  have hf : (fun σ => Grid.lift p (d.average M p (r.b m) (r.ℓ m)) σ i j) = fun σ =>
      projectCoefficient p * ∑ π, ∑ s, orbit p π s i j *
        internalAverage (d.average M p (r.b m) (r.ℓ m))
          (σ ∘ signedPermutation π (direction ∘ s)) := by
    funext σ
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,orbit,
      mul_comm (internalAverage _ _)]
  dsimp only
  rw [hf,entry_smul,entry_sum _ _ _ fun π _ => continuous_finsetSum _ fun s _ => hc π s]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  rw [entry_sum _ _ _ fun s _ => hc π s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [entry_smul,entry_turn (r.b m) (r.z m) hI π s,entry_internal (r.b m) (r.z m) hX]

/-- The tensor of the design average reads the mean of the component strain. -/
theorem tensor_limit (h : Scene S Q d.k M t ρ) (i j : Fin 3) (l : Fin n → Fin 2)
    (hy : Apart (2*ρ) y) (r : WideRow S Q y t) :
    Tendsto (fun m => entry (r.b m) (r.z m) (d.averageTensor M i j (r.b m) (r.ℓ m)) l (r.w m))
      atTop (𝓝 (designMean d S Q M t (strain i j) l y)) := by
  obtain ⟨η,c,C,hη,hc,_,hg⟩ := h.growth
  refine widen h.raw hg hη hc (fun b z ℓ w => entry b z (d.averageTensor M i j b ℓ) l w)
    (fun r => ?_) r
  have he : designMean d S Q M t (strain i j) l y = designMean d S Q M t (part .diagonal i j) l y +
      designMean d S Q M t (part .shear i j) l y := by
    simp only [designMean,(h.mean_strain (Grid.Window.standard d.k d.hk)
      (Grid.heights d.k d.height) i j _ hy).1,mul_add,Finset.sum_add_distrib]
  rw [he]
  refine ((part_limit d h .diagonal i j l hy r).add
    (part_limit d h .shear i j l hy r)).congr' (r.exact.mono fun m hr => ?_)
  have hℓ : 0 < r.ℓ m := by
    have : 0 < (r.a m).val * r.ℓ m := by rw [hr]; exact t.property
    exact (mul_pos_iff_of_pos_left (r.a m).property).mp this
  have hc (p : Part) : Continuous fun σ => Grid.lift p (d.average M p (r.b m) (r.ℓ m)) σ i j :=
    lift_continuous_component (d.average_continuous h.depth p _ hℓ) p i j
  exact (entry_add (r.b m) (r.z m) (hc .diagonal) (hc .shear) l (r.w m)).symm

theorem designMean_turn (h : Scene S Q d.k M t ρ) {O : Stress.Tensor} (hO : Oᵀ * O = 1)
    (i j : Fin 3) (l : Fin n → Fin 2) (hy : Apart (2*ρ) y)
    (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) :
    designMean d S Q M t (strain i j) l (fun i => O *ᵥ y i) =
      ∑ a, ∑ b, O i a * O j b * designMean d S Q M t (strain a b) l y := by
  simp only [designMean,h.mean_covariant _ _ hO i j _ hy hy',Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
