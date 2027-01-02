module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Equation

/-! Read the transport on a finite directional basis. Scalar replacement and right multiplication together recover the full operator at every diagonal coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Module Selection.Path Selection.Path.Series Selection.Path.Secant
open WordJet PowerSeries
open scoped Classical

variable {X I ι σ : Type} [Fintype ι] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Module.Basis I ℝ X) (v : Family σ X X) (s : σ)

variable [FiniteDimensional ℝ X]

theorem projection (T : FormalMultilinearSeries ℝ X X) (ht : T 0 = 0)
    (P : FormalMultilinearSeries ℝ X (X →L[ℝ] (ι → ℝ)))
    {f : X → Direction} (y : X) (a : ι)
    (h : ∀ n x, P n (fun _ => x) y a = coeff n (f x)) (x : X) (n : ℕ) :
    coeff n (replace T f x) = P.comp T n (fun _ => x) y a := by
  let L := (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) y)
  have he : f = Profile.ray (L.compFormalMultilinearSeries P) := by
    funext z
    ext j
    rw [Profile.ray,coeff_mk,← h]
    rfl
  rw [he,replace_ray ht,Series.linear_comp,Profile.ray,coeff_mk]
  rfl

theorem action (P : Family σ X (X →L[ℝ] (ι → ℝ)))
    (f : I → X → Direction) (x y : X) (a : ι) (n : ℕ)
    (h : ∀ i k z, P s k (fun _ => z) (b i) a = coeff k (f i z)) :
    (Move.transfer P v ⋄ (Series.identity σ X X + derivative v)) s n (fun _ => x) y a =
      coeff n (pull b (Move.renewal v s) f x y) := by
  let T := Move.renewal v s
  rw [chain_value,pull,map_sum]
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let z := T.derivSeries (n-j) (fun _ => x) y
  let L := (P s).comp T j (fun _ => x)
  change L z a = _
  conv_lhs => rw [← b.sum_repr z,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have he := projection T (Move.renewal_zero v s) (P s) (b i) a (h i) x j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,component_coeff]
  exact congrArg (· * b.repr z i) he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
