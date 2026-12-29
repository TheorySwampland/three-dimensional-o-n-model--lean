module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-! # Reflection of the stress secant in the third coordinate

Both reflected endpoints carry the same cubic character. The translated
stencil has forward displacement in the transverse directions and
backward displacement in the direction normal to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (incr)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Displacement (inBox_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stress.Fixed.Construction.Displacement.Odd (Parity)

def flip : Site → Site := (Parity.axial 2).point

def sign (i : Fin 3) : ℝ := if i = 2 then -1 else 1

theorem flip_add (x y : Site) : flip (x+y) = flip x + flip y :=
  (Parity.axial 2).add x y

theorem axis_eq (N : ℕ) (x : Site) :
    axisReflection 2 (2*N) x = stride (2*N) 2 + flip x := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [axisReflection,stride,flip,Parity.point,Parity.axial,sub_eq_add_neg]
  simp [axisReflection,stride,flip,Parity.point,Parity.axial,hi]

theorem tensor_flip (hU : CubicTensor U) (σ : SpinConfiguration 2) (i j : Fin 3) :
    U (σ ∘ flip) i j = sign i * sign j * U σ i j := by
  have he (k : Fin 3) : (Stress.direction (!((Parity.axial 2).flip k)) : ℝ) = sign k := by
    by_cases hk : k = 2 <;> simp [Stress.direction,Parity.axial,sign,hk]
  unfold flip
  rw [(Parity.axial 2).reindex,hU]
  simp only [Equiv.refl_symm,Equiv.refl_apply,he]

theorem reflected_atom (hU : CubicTensor U) (σ : SpinConfiguration 2)
    (N : ℕ) (u : Site) (i j : Fin 3) :
    U (moveSpin u (σ ∘ axisReflection 2 (2*N))) i j =
      sign i * sign j * U (moveSpin (stride (2*N) 2 + flip u) σ) i j := by
  rw [← tensor_flip hU]
  refine congrArg (fun ω => U ω i j) ?_
  funext z
  change σ (axisReflection 2 (2*N) (u+z)) = σ (stride (2*N) 2 + flip u + flip z)
  rw [axis_eq,flip_add,add_assoc]

theorem reflected_delta (hU : CubicTensor U) (σ : SpinConfiguration 2)
    (N r : ℕ) (k j : Fin 3) :
    incr (stride r k) (fun τ => U τ k j) (σ ∘ axisReflection 2 (2*N)) =
      sign k * sign j * (U (moveSpin (stride (2*N) 2 + flip (stride r k)) σ) k j -
        U (moveSpin (stride (2*N) 2) σ) k j) := by
  have h₀ : U (σ ∘ axisReflection 2 (2*N)) k j =
      sign k * sign j * U (moveSpin (stride (2*N) 2) σ) k j := by
    rw [← tensor_flip hU]
    exact congrArg (fun ω => U ω k j) (show σ ∘ axisReflection 2 (2*N) =
      moveSpin (stride (2*N) 2) σ ∘ flip from funext fun z => congrArg σ (axis_eq N z))
  change U (moveSpin (stride r k) (σ ∘ axisReflection 2 (2*N))) k j -
    U (σ ∘ axisReflection 2 (2*N)) k j = _
  rw [reflected_atom hU,h₀,mul_sub]

theorem jump_sq {r N : ℕ} (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box r : Set Site))
    (hr : r+r ≤ N) (j : Fin 3) :
    Shell.mirror ν (jump U j r) N ^ 2 =
      ∑ i, ∑ k, sign k * sign j *
        (cross ν U j i k (stride (2*N) 2 + flip (stride r k) - stride r i) -
         cross ν U j i k (stride (2*N) 2 + flip (stride r k)) -
         cross ν U j i k (stride (2*N) 2 - stride r i) +
         cross ν U j i k (stride (2*N) 2)) := by
  have h := jump_local hν (fun i k => inBox_bounded ν (hb i k) (hs i k)) j
  rw [Shell.mirror_sq hν h.measurable h.memLp h.dependsOn hr]
  let F := fun i => incr (stride r i) (fun σ => U σ i j)
  let G := fun i (σ : SpinConfiguration 2) => F i (σ ∘ axisReflection 2 (2*N))
  have hf (i) : IsBoundedObservable (F i) := ((hb i j).translate _).sub (hb i j)
  have hg (i) : IsBoundedObservable (G i) := (hf i).reindex _
  simp only [jump,Finset.sum_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∫ σ, ∑ i, ∑ k, F i σ * G k σ ∂ν.toMeasure) = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((hf i).mul (hg k)).integrable ν]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => ((hf i).mul (hg k)).integrable ν]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold G F
  simp only [reflected_delta hU,mul_left_comm _ (sign k * sign j)]
  rw [integral_const_mul]
  exact congrArg (sign k * sign j * ·) (cross_difference hν hb j i k _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
