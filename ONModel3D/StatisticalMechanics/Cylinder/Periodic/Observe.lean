module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Walk
import Mathlib.Tactic

/-! An insertion at an interior layer cuts a fixed-endpoint path into
the product of the two positive-time transfer kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory FixedCenter
open FixedCenter.Large.Cylinder (power)

def mark (j k : ℕ) : Fin (k+j+1) := ⟨j,by omega⟩

theorem mark_zero (k : ℕ) : mark 0 k = 0 := rfl

theorem mark_succ (j k : ℕ) : mark (j+1) k = (mark j k).succ := rfl

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : C(X × X, ℂ)) (μ : Measure X) [IsProbabilityMeasure μ]

theorem advance (g : C(X,ℂ)) (j k : ℕ) (x y : X) :
    (∫ z, K (x,z) * (∫ u, g u * power μ K j (z,u) * power μ K k (u,y) ∂μ) ∂μ) =
      ∫ u, g u * power μ K (j+1) (x,u) * power μ K k (u,y) ∂μ := by
  have hc : Continuous fun p : X × X =>
      K (x,p.1) * (g p.2 * power μ K j (p.1,p.2) * power μ K k (p.2,y)) :=
    (K.continuous.comp (continuous_const.prodMk continuous_fst)).mul
      (((g.continuous.comp continuous_snd).mul (power μ K j).continuous).mul
        ((power μ K k).continuous.comp (continuous_snd.prodMk continuous_const)))
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun z u => K (x,z) *
      (g u * power μ K j (z,u) * power μ K k (u,y)))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae <| ae_of_all _ fun u => ?_
  dsimp only
  rw [Large.Cylinder.power_succ,Large.Cylinder.comp_apply,← integral_const_mul,
    ← integral_mul_const]
  refine integral_congr_ae <| ae_of_all _ fun z => ?_
  dsimp only
  ring

theorem integral_observe (g : C(X,ℂ)) (j k : ℕ) (x y : X) :
    (∫ s, g (s (mark j k)) * walk K x y (k+j+1) s ∂Measure.pi (fun _ : Fin (k+j+1) => μ)) =
      ∫ z, g z * power μ K j (x,z) * power μ K k (z,y) ∂μ := by
  have hc (j : ℕ) (x : X) : Continuous (fun s : Fin (k+j+1) → X =>
      g (s (mark j k)) * walk K x y (k+j+1) s) :=
    (g.continuous.comp (continuous_apply _)).mul (continuous_walk K x y _)
  induction j generalizing x with
  | zero =>
    rw [Large.Charge.integral_cons k (hc 0 x)]
    refine integral_congr_ae <| ae_of_all _ fun z => ?_
    simp only [mark_zero,Fin.cons_zero,walk_cons,integral_const_mul,integral_walk,
      Large.Cylinder.power,mul_assoc]
  | succ j ih =>
    refine (Large.Charge.integral_cons (μ := μ) (k+j+1) (hc (j+1) x)).trans ?_
    rw [← advance]
    refine integral_congr_ae <| ae_of_all _ fun z => ?_
    dsimp only
    rw [← ih z,← integral_const_mul]
    refine integral_congr_ae <| ae_of_all _ fun s => ?_
    simp only [mark_succ,Fin.cons_succ,walk_cons,mul_left_comm]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
