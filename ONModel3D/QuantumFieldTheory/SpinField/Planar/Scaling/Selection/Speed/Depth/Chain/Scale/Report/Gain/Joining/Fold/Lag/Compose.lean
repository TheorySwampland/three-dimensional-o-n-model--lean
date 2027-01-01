module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Chain
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Both coordinate changes act on the original series. Their differentiated right factors multiply in the same order as the derivatives of the composed maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Module WordJet PowerSeries Finset
open Selection.Path Selection.Path.Series
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X)
    {R T : FormalMultilinearSeries ℝ X X}

omit [Fintype I] in
theorem replace_component (hT : T 0 = 0) (R : FormalMultilinearSeries ℝ X X)
    (i : I) (y x : X) (n : ℕ) :
    coeff n (replace T (Profile.ray (component b R i y)) x) =
      b.repr (((R.derivSeries.comp T) n (fun _ => x)) y) i := by
  rw [replace_ray hT,Profile.ray,coeff_mk,component]
  let L := (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ X y)
  change (L.compFormalMultilinearSeries R.derivSeries).comp T n (fun _ => x) =
    L (R.derivSeries.comp T n (fun _ => x))
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,
    FormalMultilinearSeries.compAlongComposition_apply,ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem component_chain (hT : T 0 = 0) (R : FormalMultilinearSeries ℝ X X)
    (i : I) (x y : X) :
    Profile.ray (component b (R.comp T) i y) x =
      ∑ a, replace T (Profile.ray (component b R i (b a))) x *
        Profile.ray (component b T a y) x := by
  ext n
  rw [component_coeff,derivative_chain _ hT,_root_.sum_apply]
  change b.coord i (∑ j ∈ range (n+1), (R.derivSeries.comp T j (fun _ => x))
    (T.derivSeries (n-j) (fun _ => x) y)) = _
  rw [map_sum,map_sum]
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let z := T.derivSeries (n-j) (fun _ => x) y
  change b.coord i ((R.derivSeries.comp T j (fun _ => x)) z) = _
  conv_lhs => rw [← b.sum_repr z,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [replace_component b hT,component_coeff,map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem pull_chain (hT : T 0 = 0) (R : FormalMultilinearSeries ℝ X X)
    (f : I → X → Direction) (x y : X) :
    pull b T (fun a z => pull b R f z (b a)) x y = pull b (R.comp T) f x y := by
  let g (i a : I) (z : X) :=
    replace R (f i) z * Profile.ray (component b R i (b a)) z
  have hg (i a : I) : Arm.Graded (g i a) :=
    (Profile.ray_graded _).mul (Profile.ray_graded _)
  have he (a : I) : replace T (fun z => pull b R f z (b a)) x =
      ∑ i, replace (R.comp T) (f i) x * replace T (Profile.ray (component b R i (b a))) x := by
    refine (replace_sum (f := fun i => g i a) hT (fun i _ => hg i a) x).trans ?_
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [replace_mul hT (show Arm.Graded (replace R (f i)) from Profile.ray_graded _)
      (Profile.ray_graded _) x,replace_replace hT]
  change ∑ a, replace T (fun z => pull b R f z (b a)) x *
    Profile.ray (component b T a y) x = _
  simp_rw [he,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [component_chain b hT,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
