module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The finite signed color symmetry identifies the full two-point
matrix at a moving sample from its single normalized axis value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal UnitTwoPoint)
open Stress.Shear.Net Filter
open scoped Topology

variable {Q μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {n : ℕ} {x : Config 2 n}
    {p : Seminorm ℝ (SpinTest 2)} {C : ℝ} {G : Reference.Source}

theorem colors (h : RepresentsCompactMoments μ K) (hs : Smooth K)
    (ho : SignedLaw μ) (e : Equiv.Perm (Fin 2)) (s : Fin 2 → Bool)
    (a : Fin n → Fin 2) (hx : Function.Injective x) :
    K n a x = (∏ i, Color.coeff s (a i)) * K n (e ∘ a) x := by
  have ht (u : Fin n → Fin 2) := bump_limit h hs u hx (Rotation.probes x)
    (Rotation.probes_bump x)
  exact tendsto_nhds_unique (ht a) (((ht (e ∘ a)).const_mul _).congr fun m =>
    (ho.moment e s a (Rotation.probes x m)).symm)

theorem components (h : RepresentsCompactMoments μ K) (hs : Smooth K)
    (ho : SignedLaw μ) (i j : Fin 2) {z : Config 2 2} (hz : Function.Injective z) :
    K 2 ![i,j] z = if i = j then K 2 ![0,0] z else 0 := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have ha := colors h hs ho (Equiv.swap i 0) (fun _ => true) ![i,i] hz
    have hb : (Equiv.swap i 0) ∘ ![i,i] = ![0,0] := by
      funext r
      fin_cases r <;> simp
    erw [hb] at ha
    simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← sq,
      Color.coeff_sq,one_mul] using! ha
  rw [ite_eq_right he]
  have ha := colors h hs ho (Equiv.refl _) (fun a => decide (a = i)) ![i,j] hz
  have hb : (Equiv.refl (Fin 2)) ∘ ![i,j] = ![i,j] := rfl
  erw [hb] at ha
  norm_num [Fin.prod_univ_two,Color.coeff,Stress.direction,Ne.symm he] at ha
  have h₀ : K 2 ![i,j] z = -K 2 ![i,j] z := ha
  linarith only [h₀]

theorem twoPoint (h : Spherical.Physical Q p C G μ K δ) (ho : SignedLaw μ)
    (ha : K 2 ![0,0] ![0,Pi.single 0 1] = 1) : UnitTwoPoint K δ := by
  intro i j x y hxy
  have hx : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  rw [components h.moments h.smooth ho i j hx,
    Thermal.Crossing.pair_of_axis h.primary ha hxy]
  rfl

end Coupling.Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
