module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Inversion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The measure factors of Kelvin change of variables cancel the
magnetic weights in the stress transformation. Only the tensor at
the observation point and its sixth power of the radius remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Element (boxOf Admissible compact_boxOf)
open Planar.Stress.WardFlux (entry)
open FirstZero.Ball (integrate)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)
    {n : ℕ} {f : Fin n → RealTest} {w : Point 2}


open Planar.Stress (Tensor)
open Planar.Stress.WardFlux (singleStress entry_expansion)
open Planar.Stress.Insertion.Radial.Mirror (active_primary)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open QFTInfra.CFT
open FirstZero.Ball (pull weight weight_cancel)
open UniqueCFT.Kelvin (positions)

def rotated (w : Point 2) : Tensor :=
  reflection w * Matrix.single 0 0 1 * (reflection w).transpose

def marked (l : Fin n → Fin 2) (w : Point 2) (A : Tensor) (x : Config 2 n) :=
  singleStress (Element.G X) A l (reflect x) w

theorem expansion (hf : Admissible f) (hw : 0 < w 0) (l : Fin n → Fin 2) (A : Tensor) :
    integrate (marked X l w A) f =
      ∑ i, ∑ j, A i j * integrate (component X l w i j) f := by
  have hi (i j) := (integrable_component X hf hw l i j).const_mul (A i j)
  unfold integrate
  simp only [← integral_const_mul]
  have hs (i) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp only [← hs]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (∏ i, f i (x i)) = 0
  · simp only [hx,mul_zero,Finset.sum_const_zero]
  have hm : x ∈ boxOf f := fun i _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  rw [marked,singleStress,entry_expansion (Jump.fields X).stress l (injective hf hw hm)]
  simp only [component,Finset.sum_mul,mul_assoc]

private theorem radius_reverse (x : Point 2) : radius (reverseTime 2 x) = radius x := by
  unfold radius
  simp [Fin.sum_univ_three,reverseTime]

private theorem commutes (x : Config 2 n) :
    reflect (positions x) = inversion ∘ reflect x := by
  funext i
  change reverseTime 2 (inversion (x i)) = inversion (reverseTime 2 (x i))
  rw [inversion,inversion,radius_reverse]
  funext k
  by_cases hk : k = 0 <;> simp [reverseTime,hk]

theorem covariance (hf : Admissible f) (hw : 0 < w 0) (l : Fin n → Fin 2) :
    integrate (marked X l (inversion w) (rotated w)) (kelvin X.Δ ∘ f) =
      radius w ^ 6 * integrate (component X l w 0 0) f := by
  rw [(kelvin_acts X.Δ).integrate_pull _ _ (good hf)]
  unfold integrate
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (∏ i, f i (x i)) = 0
  · rw [hx,mul_zero,mul_zero,mul_zero]
  have hm : x ∈ boxOf f := fun i _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  have hp : (Element.G X).IsPrimary (fun _ => X.Δ) :=
    active_primary X.system.geometry.conformal X.system.geometry.bounded
      X.stress.covariant X.stress.neutral
  have hr (i : Fin n) : reflect x i ≠ 0 := fun he => (past hf hm i).ne (congrFun he 0)
  have hs := stress_inversion hp l (y := reflect x) (injective hf hw hm)
    (nonzero hw) hr (Matrix.single 0 0 1)
  have he : (∏ i, radius (reflect x i) ^ (2*X.Δ)) = FirstZero.Ball.weight X.Δ x :=
    Finset.prod_congr rfl fun i _ => congrArg (· ^ (2*X.Δ)) (radius_reverse (x i))
  rw [he] at hs
  have hc := weight_cancel X.Δ (x := x) (fun i => (good hf i).nonzero (hm i (mem_univ _)))
  rw [pull,marked,commutes,rotated,hs]
  change _ * (_ * _ * component X l w 0 0 x) * _ = _
  calc
    _ = FirstZero.Ball.weight (-X.Δ) x * FirstZero.Ball.weight X.Δ x * (radius w ^ 6 * (component X l w 0 0 x *
        ∏ i, f i (x i))) := by ring
    _ = _ := by rw [hc,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
