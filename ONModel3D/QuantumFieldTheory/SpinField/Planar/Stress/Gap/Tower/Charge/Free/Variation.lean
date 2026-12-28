module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot

/-! # Weighted differentiation on the magnetic slots -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

open WardFlux (jac)

variable {s c : ℝ} {u : ℝ → Config 2 m} {f : Fin m → ℝ → ℝ}

theorem place_deriv
    (hu : ∀ i, HasDerivAt (fun r => u r i) (c • V (u s i)) s) :
    HasDerivAt (fun r => place (u r))
      (c • ∑ i : Fin m, Pi.single i.succ.succ (V (u s i))) s := by
  refine hasDerivAt_pi.mpr fun j => ?_
  cases j using Fin.cases with
  | zero =>
    simp only [place,Fin.cons_zero,Pi.smul_apply,Finset.sum_apply,
      Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero _)),Finset.sum_const_zero,smul_zero]
    exact hasDerivAt_const _ _
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      simp only [place,Fin.cons_succ,Fin.cons_zero,Pi.smul_apply,Finset.sum_apply,
        Pi.single_apply,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero _),ite_false,
        Finset.sum_const_zero,smul_zero]
      exact hasDerivAt_const _ _
    | succ j =>
      simpa only [place,Fin.cons_succ,Pi.smul_apply,Finset.sum_apply,
        Pi.single_apply,Fin.succ_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hu j

theorem product_deriv {g : Fin m → ℝ}
    (hf : ∀ i, HasDerivAt (f i) (f i s * g i) s) :
    HasDerivAt (fun r => ∏ i, f i r) ((∏ i, f i s) * ∑ i, g i) s := by
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hf i)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,← mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem weighted_deriv {S : Config 2 (m+2) → ℝ}
    (hS : DifferentiableAt ℝ S (place (u s)))
    (hu : ∀ i, HasDerivAt (fun r => u r i) (c • V (u s i)) s)
    (hf : ∀ i, HasDerivAt (f i)
      (f i s * (c * (Δ/3 * ∑ k, jac V (u s i) k k))) s) :
    HasDerivAt (fun r => (∏ i, f i r) * S (place (u r)))
      ((∏ i, f i s) * c * ∑ i : Fin m,
        localAction Δ S (place (u s)) V i.succ.succ) s := by
  have hd := hS.hasFDerivAt.comp_hasDerivAt s (place_deriv hu)
  refine ((product_deriv hf).mul hd).congr_deriv ?_
  simp only [localAction,place,Fin.cons_succ,map_smul,map_sum,smul_eq_mul,
    Function.comp_apply,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Fin.sum_univ_three]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
