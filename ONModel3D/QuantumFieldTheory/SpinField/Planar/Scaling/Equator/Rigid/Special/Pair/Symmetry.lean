module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Reflect

/-! # Cubic covariance of every translated two-entry reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (incr)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

def pos (a b c : ℤ) : Site := ![a,b,c]

variable (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))

include hν hU hb

theorem cross_cubic (j i k : Fin 3) (z : Site)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    let R := signedPermutation π (Stress.direction ∘ s)
    let D := fun i => (Stress.direction (s (π.symm i)):ℝ) * Stress.direction (s (π.symm j))
    cross ν U j i k z = D i * D k * cross ν U (π.symm j) (π.symm i) (π.symm k) (R z) := by
  intro R D
  have hr := integral_signedPermutation (Threshold.reflected hν).1.cubic π s
    ((hb i j).1.mul ((hb k j).translate z).1)
  have he (σ : SpinConfiguration 2) :
      moveSpin z (σ ∘ R) = moveSpin (R z) σ ∘ R := by
    funext y
    change σ (R (z+y)) = σ (R z+R y)
    congr 1
    funext p
    simp [R,signedPermutation,mul_add]
  refine hr.symm.trans ?_
  change (∫ σ, U (σ ∘ R) i j * U (moveSpin z (σ ∘ R)) k j ∂ν.toMeasure) = _
  rw [cross,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [he]
  unfold R D
  rw [hU,hU]
  unfold moveSpin
  ring

theorem cross_symm (j i k : Fin 3) (x : Site) :
    cross ν U j i k x = cross ν U j k i x := by
  have hs := translated_cross hν hb j k i x 0
  rw [zero_sub] at hs
  have he : cross ν U j i k x = cross ν U j k i (-x) := by
    unfold cross
    refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans hs
    have h0 : moveSpin 0 σ = σ := funext fun y => congrArg σ (zero_add y)
    simp only [h0]
    exact mul_comm (U σ i j) (U (moveSpin x σ) k j)
  rw [he]
  have h := cross_cubic hν hU hb j k i (-x) (Equiv.refl _) (fun _ => false)
  have hf : signedPermutation (Equiv.refl _) (Stress.direction ∘ fun _ => false) (-x) = x := by
    funext p
    simp [signedPermutation,Stress.direction]
  simpa [hf,Stress.direction] using h

theorem cross_swap (i k : Fin 3) (a b c : ℤ) :
    cross ν U 2 i k (pos a b c) =
      cross ν U 2 ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) k) (pos b a c) := by
  have he : signedPermutation (Equiv.swap 0 1) (Stress.direction ∘ fun _ => true)
      (pos a b c) = pos b a c := by
    funext p
    fin_cases p <;> simp [signedPermutation,pos,Stress.direction,Equiv.swap_apply_def]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simpa [he,h2,Stress.direction] using
    cross_cubic hν hU hb 2 i k (pos a b c) (Equiv.swap 0 1) (fun _ => true)

theorem cross_flip (i k : Fin 3) (a b c : ℤ) :
    cross ν U 2 i k (pos (-a) b c) =
      (if i=0 then -1 else 1)*(if k=0 then -1 else 1)*cross ν U 2 i k (pos a b c) := by
  let s := fun j : Fin 3 => decide (j ≠ 0)
  have he : signedPermutation (Equiv.refl _) (Stress.direction ∘ s) (pos (-a) b c) = pos a b c := by
    funext p
    fin_cases p <;> simp [signedPermutation,pos,Stress.direction,s]
  have hg (j : Fin 3) :
      (Stress.direction (s j) : ℝ) = if j=0 then -1 else 1 := by
    by_cases hj : j = 0 <;> simp [Stress.direction,s,hj]
  simpa [he,hg] using cross_cubic hν hU hb 2 i k (pos (-a) b c) (Equiv.refl _) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
