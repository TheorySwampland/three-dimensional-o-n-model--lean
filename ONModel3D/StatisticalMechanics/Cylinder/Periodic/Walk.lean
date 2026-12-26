module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Ring
import Mathlib.Tactic

/-! A path with fixed endpoints. Integration over n interior layers
produces the transfer kernel for n+1 steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory FixedCenter

variable {X : Type*} [TopologicalSpace X] (K : C(X × X, ℂ))

def walk (x y : X) : (n : ℕ) → (Fin n → X) → ℂ
  | 0,_ => K (x,y)
  | n+1,s => Large.Charge.chain K n x s * K (s (Fin.last n),y)

theorem walk_cons (n : ℕ) (x y z : X) (s : Fin n → X) :
    walk K x y (n+1) (Fin.cons z s) = K (x,z) * walk K z y n s := by
  cases n with
  | zero =>
    rw [walk,walk,Large.Charge.chain,Fin.prod_univ_zero,mul_one]
    rfl
  | succ n =>
    rw [walk,walk,Large.Charge.chain_cons,← Fin.succ_last,Fin.cons_succ,mul_assoc]

theorem ring_walk (n : ℕ) (x : X) (s : Fin (n+1) → X) :
    Large.Charge.ring K (n+1) (Fin.cons x s) = walk K x x (n+1) s :=
  Large.Charge.ring_cons K n x s

theorem continuous_walk (x y : X) (n : ℕ) : Continuous (walk K x y n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    exact ((Large.Charge.continuous_chain K n).comp (Continuous.prodMk_right x)).mul
      (K.continuous.comp ((continuous_apply (Fin.last n)).prodMk continuous_const))

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_walk (n : ℕ) (x y : X) :
    (∫ s, walk K x y n s ∂Measure.pi (fun _ : Fin n => μ)) =
      Large.Cylinder.power μ K n (x,y) := by
  induction n generalizing x with
  | zero =>
    simp only [walk,integral_const,probReal_univ,one_smul]
    rfl
  | succ n ih =>
    rw [Large.Charge.integral_cons n (continuous_walk K x y (n+1)),
      Large.Cylinder.power_succ,Large.Cylinder.comp_apply]
    refine integral_congr_ae <| ae_of_all _ fun z => ?_
    simp only [walk_cons,integral_const_mul,ih]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
