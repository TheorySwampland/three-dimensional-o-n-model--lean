module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The internal symmetry of the law acts on the point values of
its compact moment densities, with no choice of Wightman extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal OrthogonalLaw UnitTwoPoint)
open Stress.Shear.Net Filter
open scoped Topology

variable {Q μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {n : ℕ} {x : Config 2 n}

theorem signed_value (h : RepresentsCompactMoments μ K) (hs : Smooth K)
    (ho : OrthogonalLaw μ) (e : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool)
    (a : Fin n → Fin 2) (hx : Function.Injective x) :
    K n a x = (∏ i, Color.coeff s (a i)) * K n (e ∘ a) x := by
  have ht (u : Fin n → Fin 2) := bump_limit h hs u hx (Rotation.probes x)
    (Rotation.probes_bump x)
  exact tendsto_nhds_unique (ht a) (((ht (e ∘ a)).const_mul _).congr fun m =>
    (Color.moment ho e s a (Rotation.probes x m)).symm)

theorem pair_components (h : RepresentsCompactMoments μ K) (hs : Smooth K)
    (ho : OrthogonalLaw μ) (i j : Fin 2) {z : Config 2 2} (hz : Function.Injective z) :
    K 2 ![i,j] z = if i = j then K 2 ![0,0] z else 0 := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have ha := signed_value h hs ho (Equiv.swap i 0) (fun _ => true) ![i,i] hz
    have hb : (Equiv.swap i 0) ∘ ![i,i] = ![0,0] := by
      funext r
      fin_cases r <;> simp
    erw [hb] at ha
    simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← sq,
      Color.coeff_sq,one_mul] using! ha
  · rw [ite_eq_right he]
    have ha := signed_value h hs ho (Equiv.refl _) (fun a => decide (a = i)) ![i,j] hz
    have hb : (Equiv.refl (Fin 2)) ∘ ![i,j] = ![i,j] := rfl
    erw [hb] at ha
    norm_num [Fin.prod_univ_two,Color.coeff,Stress.direction,Ne.symm he] at ha
    have hs : K 2 ![i,j] z = -K 2 ![i,j] z := ha
    linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
