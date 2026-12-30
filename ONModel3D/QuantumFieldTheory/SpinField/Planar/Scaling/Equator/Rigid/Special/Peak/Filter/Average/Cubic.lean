module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayPrediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Vector
import Mathlib.Tactic.Ring

/-! The cubic projection of a scalar intertwines its central gradient
with the polar projection. Both projections contract every wall price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average

open Filter Critical NonGaussian
open Stress (direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Root (CubeAction prediction_internalAverage_le)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Displacement (step)

variable {ν : Grid.Law} {s t U : ℝ} {X Y : Observable} {V W : Fin 3 → Observable} {n : ℕ}

def act (g : CubeAction) (X : Observable) : Observable :=
  fun σ => X (σ ∘ signedPermutation g.1 (direction ∘ g.2))

def rotate (g : CubeAction) (V : Fin 3 → Observable) (i : Fin 3) : Observable :=
  (direction (g.2 i):ℝ) • act g (V (g.1 i))

def cube (X : Observable) : Observable :=
  (Fintype.card CubeAction:ℝ)⁻¹ • ∑ g, act g X

def polar (V : Fin 3 → Observable) : Fin 3 → Observable :=
  (Fintype.card CubeAction:ℝ)⁻¹ • ∑ g, rotate g V

private theorem card_pos : 0 < (Fintype.card CubeAction : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

theorem bounded (hX : IsBoundedObservable X) : IsBoundedObservable (cube X) :=
  (IsBoundedObservable.finsetSum (fun g => act g X) (fun _ => hX.reindex _) _).smul _

theorem support (hX : DependsOn X (box n : Set Site)) : DependsOn (cube X) (box n : Set Site) := by
  intro σ τ h
  simp only [cube,Pi.smul_apply,Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun g _ => hX fun x hx => h _ (signedPermutation_mem_box g.1 g.2 hx)

theorem scalar (hX : Displacement.Invariant X) : Scalar (cube X) := by
  constructor
  · intro O σ τ he
    simp only [cube,Pi.smul_apply,Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun g _ => hX O _ _ fun x =>
      he (signedPermutation g.1 (direction ∘ g.2) x)
  intro σ π a
  simp only [cube,Pi.smul_apply,Finset.sum_apply,act,Fintype.sum_prod_type,
    Function.comp_assoc,Stress.Fixed.compose_permutation]
  exact congrArg ((Fintype.card CubeAction:ℝ)⁻¹ • ·) (Stress.Fixed.sum_rotate π a
    (fun ρ b => X (σ ∘ signedPermutation ρ (direction ∘ b))))

theorem act_price (g : CubeAction) (n : ℕ) (X : Observable) :
    prediction (act g X) n = prediction X n := prediction_signedPermutation X n g.1 g.2

theorem price (hX : IsBoundedObservable X) (n : ℕ) : prediction (cube X) n ≤ prediction X n := by
  rw [cube,prediction_smul,abs_of_pos (inv_pos.mpr card_pos),inv_mul_le_iff₀ card_pos]
  refine (prediction_finsetSum_le n (fun g => act g X) (fun _ => hX.reindex _) _).trans_eq ?_
  simp only [act_price,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem fixed (h : Polar V) : polar V = V := by
  have he (g) : rotate g V = V := by
    funext i σ
    simp only [rotate,Pi.smul_apply,smul_eq_mul,act,h.cubic]
    cases g.2 i <;> norm_num [direction]
  simp only [polar,he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ card_pos.ne']

theorem subtract (V W : Fin 3 → Observable) : polar (V-W) = polar V - polar W := by
  have he (g) : rotate g (V-W) = rotate g V - rotate g W := by
    funext i σ
    simp only [rotate,Pi.sub_apply,Pi.smul_apply,act,smul_sub]
  simp only [polar,he,Finset.sum_sub_distrib,smul_sub]

theorem derivative (s : ℝ) (g : CubeAction) (X : Observable) :
    grad s (act g X) = rotate g (grad s X) := by
  funext i σ
  let θ := signedPermutation g.1 (direction ∘ g.2)
  have hm (u : Site) : QFTInfra.LatticeMaximalCorrelation.translate u (σ ∘ θ) =
      QFTInfra.LatticeMaximalCorrelation.translate (θ u) σ ∘ θ := Grid.move_perm σ g.1 g.2 u
  unfold θ at hm
  simp only [grad_apply,rotate,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,act,shift,Function.comp_apply,
    hm,Grid.neg_perm,Grid.step_perm]
  cases g.2 i <;> norm_num [direction]
  ring

theorem gradient (s : ℝ) (X : Observable) : grad s (cube X) = polar (grad s X) := by
  have hsum (S : Finset CubeAction) :
      grad s (∑ g ∈ S, act g X) = ∑ g ∈ S, rotate g (grad s X) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty,grad_zero]
    | @insert g S hg ih => rw [Finset.sum_insert hg,Finset.sum_insert hg,grad_add,ih,derivative]
  rw [cube,grad_smul,hsum,polar]

theorem rotation_price (s : ℝ) (g : CubeAction) (V : Fin 3 → Observable) :
    m s (rotate g V) = m s V := by
  unfold m
  refine Fintype.sum_equiv g.1 _ _ fun i => ?_
  rw [rotate,prediction_smul,act_price]
  cases g.2 i <;> norm_num [direction]

theorem vector_price (hV : ∀ i, IsBoundedObservable (V i)) (s : ℝ) : m s (polar V) ≤ m s V := by
  have hb (g i) : IsBoundedObservable (rotate g V i) := ((hV _).reindex _).smul _
  rw [polar,m_smul,abs_of_pos (inv_pos.mpr card_pos),inv_mul_le_iff₀ card_pos]
  have hv : m s (∑ g, rotate g V) ≤ ∑ g, m s (rotate g V) := by
    simp only [m,Finset.sum_apply]
    rw [Finset.sum_comm (s := Finset.univ (α := CubeAction))]
    exact Finset.sum_le_sum fun i _ => prediction_finsetSum_le _
      (fun g => rotate g V i) (fun g => hb g i) _
  exact hv.trans_eq (by simp only [rotation_price,Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average
end
