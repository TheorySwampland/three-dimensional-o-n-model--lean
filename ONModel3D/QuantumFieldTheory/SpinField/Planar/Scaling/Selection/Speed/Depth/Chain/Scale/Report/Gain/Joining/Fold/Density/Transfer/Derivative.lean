module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pull

/-! Compose the directional derivative first. This representation uses the same series in every direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

open Reference Finset PowerSeries WordJet
open Selection.Path Selection.Path.Series
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {X I A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype A]
    (b : Module.Basis I ℝ X) {R : FormalMultilinearSeries ℝ X X}
    {p : X → Direction}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

theorem tangent_read (hp : Arm.Graded p) (hR : R 0 = 0) (x y : X) (n : ℕ) :
    coeff n (Lag.replace R (fun z => tangent p z y) x) =
      ((Arm.represent p).derivSeries.comp R n (fun _ => x)) y := by
  let L := ContinuousLinearMap.apply ℝ ℝ y
  have h : (fun z => tangent p z y) =
      Profile.ray (L.compFormalMultilinearSeries (Arm.represent p).derivSeries) := by
    funext z
    ext m
    rw [tangent_rep hp,Profile.ray,coeff_mk]
    rfl
  rw [h,Lag.replace_ray hR,Profile.ray,coeff_mk]
  change (L.compFormalMultilinearSeries (Arm.represent p).derivSeries).comp R n (fun _ => x) =
    L ((Arm.represent p).derivSeries.comp R n (fun _ => x))
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,
    FormalMultilinearSeries.compAlongComposition_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem tangent_parameter (hp : Arm.Graded p) (hR : R 0 = 0) (x y : X) :
    tangent (Lag.replace R p) x y =
      Lag.pull b R (fun i z => tangent p z (b i)) x y := by
  ext n
  rw [tangent_coeff,Lag.pull,map_sum]
  have ht : (fun z => coeff (n+1) (Lag.replace R p z)) =
      fun z => (Arm.represent p).comp R (n+1) (fun _ => z) := by
    funext z
    rw [Lag.replace,Profile.ray,coeff_mk]
  rw [ht,(Lag.differentiate _ n x).fderiv,derivative_chain _ hR,_root_.sum_apply]
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  let v := R.derivSeries (n-l) (fun _ => x) y
  change ((Arm.represent p).derivSeries.comp R l (fun _ => x)) v =
    ∑ i, coeff l (Lag.replace R (fun z => tangent p z (b i)) x) *
        coeff (n-l) (Profile.ray (Lag.component b R i y) x)
  conv_lhs => rw [← b.sum_repr v,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tangent_read hp hR,Lag.component_coeff,map_smul,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
