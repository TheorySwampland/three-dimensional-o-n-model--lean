module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Average.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic
import Mathlib.Tactic.Ring

/-! Project one vector of bounded observations onto the polar
sector. In a pairing with an internally invariant probe only the
finite sum over spatial symmetries remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open WallFilter (Polar Reading)
open WallFilter.Average (vector polar rotate act)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Gap (pairing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {V : Fin 3 → Observable} {Y : Observable} {n : ℕ}

def sign (g : CubeAction) (i : Fin 3) : ℝ := Stress.direction (g.2 i)

theorem sign_sq (g : CubeAction) (i : Fin 3) : sign g i * sign g i = 1 := by
  cases h : g.2 i <;> norm_num [sign,Stress.direction,h]

theorem projected (hb : ∀ i, IsBoundedObservable (V i))
    (hs : ∀ i, DependsOn (V i) (box n : Set Site)) : Polar (vector V) := by
  have hv (i) : IsCylinderProbe (V i) := ⟨hb i,n,hs i⟩
  constructor
  · intro i O σ τ he
    simp only [vector,polar,Pi.smul_apply,Finset.sum_apply,WallFilter.Average.rotate,act]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun g _ => ?_)
    exact congrArg (_ • ·) ((hv _).internalAverage.orthogonal O _ _ fun x => he _)
  intro σ ρ t i
  simp only [vector,polar,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,WallFilter.Average.rotate,act,
    Fintype.sum_prod_type]
  rw [← Stress.Fixed.sum_rotate ρ t (fun π s => (Stress.direction (s i) : ℝ) *
    internalAverage (V (π i)) (σ ∘ signedPermutation π (Stress.direction ∘ s))),mul_left_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_assoc,Stress.Fixed.compose_permutation,Stress.Fixed.rotateSigns_direction,
    Int.cast_mul,Equiv.Perm.mul_apply]
  cases h : t i <;> norm_num [Stress.direction]

theorem vector_bounded (hb : ∀ i, IsBoundedObservable (V i)) (i : Fin 3) :
    IsBoundedObservable (vector V i) := by
  simp only [vector,polar,Pi.smul_apply,Finset.sum_apply]
  refine (IsBoundedObservable.finsetSum _ ?_ _).smul _
  exact fun g => ((hb _).internalAverage.reindex _).smul _

theorem vector_support (hs : ∀ i, DependsOn (V i) (box n : Set Site)) (i : Fin 3) :
    DependsOn (vector V i) (box n : Set Site) := by
  intro σ τ he
  simp only [vector,polar,Pi.smul_apply,Finset.sum_apply,WallFilter.Average.rotate,act]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun g _ => ?_)
  exact congrArg (_ • ·) (internalAverage_dependsOn (hs _) fun x hx =>
    he _ (signedPermutation_mem_box g.1 g.2 hx))

theorem vector_reading (hν : IsFreeBoundaryState betaChi ν) (s : ℝ)
    (hb : ∀ i, IsBoundedObservable (V i))
    (hs : ∀ i, DependsOn (V i) (box ⌊s⌋₊ : Set Site)) (i : Fin 3) :
    Reading ν s (vector V i) := by
  have hi := integral_signedPermutation (Threshold.reflected hν).1.cubic
    (Equiv.refl _) (fun _ => false) (vector_bounded hb i).1
  have he : signedPermutation (Equiv.refl _) (Stress.direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation,Stress.direction]
  simp only [he,(projected hb hs).odd,integral_neg] at hi
  exact ⟨vector_bounded hb i,vector_support hs i,neg_eq_self.mp hi⟩

theorem pairing_vector (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ i, IsBoundedObservable (V i)) (hY : IsScalarProbe Y) (k : Fin 3) :
    pairing ν (vector V k) Y = (Fintype.card CubeAction : ℝ)⁻¹ *
      ∑ g : CubeAction, sign g k * pairing ν (act g (V (g.1 k))) Y := by
  have he (g : CubeAction) : pairing ν (act g (V (g.1 k))) Y =
      pairing ν (act g (internalAverage (V (g.1 k)))) Y :=
    Gap.Infinity.pairing_average hν ((hb _).reindex _) hY
  simp_rw [he]
  simp only [pairing,vector,polar,WallFilter.Average.rotate,sign,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
    Finset.sum_mul,mul_assoc]
  rw [integral_const_mul,integral_finsetSum]
  · simp only [integral_const_mul]
  intro g _
  exact (((hb _).internalAverage.reindex _).mul hY.bounded).integrable ν |>.const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
