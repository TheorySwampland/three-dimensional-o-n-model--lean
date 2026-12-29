module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Output
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiating a product of private laws replaces one factor
at a time. A finite change of variables identifies each term with
the corresponding forced-letter expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Recovery.Layer.Band.Tree (one child)
open Recovery.Letter
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

private theorem differential_expand {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Law A) (v : I → A → ℝ) (f : (I → A) → ℝ) :
    differential p v f =
      ∑ y, (∑ i, (∏ j ∈ Finset.univ.erase i, (p j).mass (y j)) * v i (y i)) * f y := by
  have hslot (i : I) :
      (∑ a, v i a * (Law.array p).mean (fun y => f (Function.update y i a))) =
        ∑ y, (∏ j ∈ Finset.univ.erase i, (p j).mass (y j)) * v i (y i) * f y := by
    let swap (z : A × (I → A)) := (z.2 i, Function.update z.2 i z.1)
    let e := Function.Involutive.toPerm swap (by
      intro z
      simp only [swap,Function.update_self,Function.update_idem,Function.update_eq_self])
    let F (z : A × (I → A)) :=
      v i z.1 * ((∏ j, (p j).mass (z.2 j)) * f (Function.update z.2 i z.1))
    simp only [Law.mean,Law.array,Finset.mul_sum]
    rw [← Fintype.sum_prod_type F]
    change (∑ z, F z) = _
    rw [← Equiv.sum_comp e F,Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp (a : A) : (∏ j, (p j).mass ((Function.update y i a) j)) =
        (∏ j ∈ Finset.univ.erase i, (p j).mass (y j)) * (p i).mass a := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
      exact congrArg (· * (p i).mass a) (Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    change (∑ a, v i (y i) * ((∏ j, (p j).mass ((Function.update y i a) j)) *
      f (Function.update (Function.update y i a) i (y i)))) = _
    simp only [Function.update_idem,Function.update_eq_self,hp]
    calc
      _ = (∑ a, (p i).mass a) * ((∏ j ∈ Finset.univ.erase i, (p j).mass (y j)) * v i (y i) * f y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Law.total,one_mul]
  simp only [differential,hslot,Finset.sum_mul]
  exact Finset.sum_comm

theorem differential_deriv {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : ℝ → I → Law A) (v : I → A → ℝ) (f : (I → A) → ℝ) {x : ℝ}
    (hp : ∀ i a, HasDerivAt (fun t => (p t i).mass a) (v i a) x) :
    HasDerivAt (fun t => (Law.array (p t)).mean f) (differential (p x) v f) x := by
  simp only [differential_expand,Law.mean,Law.array]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun y _ => ?_
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => (p t i).mass (y i)) (f' := fun i => v i (y i)) (fun i _ => hp i (y i))
  simpa only [smul_eq_mul] using h.mul_const (f y)

theorem output_deriv_rows {A : Type} [Fintype A] {l m : ℕ}
    (K : Site → Word A m → Law A) (p : ℝ → Sensor A 0 l) (σ : Ω)
    (v : ↥(box m) → A → ℝ) {x : ℝ}
    (hp : ∀ j a, HasDerivAt (fun t => ((p t).read σ (child m 0 j)).mass a) (v j a) x) (a : A) :
    HasDerivAt (fun t => ((one (p t) m K).output.read σ 0).mass a)
      (differential (Noise.laws (p x) m 0 σ) v (fun y => (K 0 y).mass a)) x :=
  differential_deriv (fun t => Noise.laws (p t) m 0 σ) v (fun y => (K 0 y).mass a) hp

theorem output_deriv {A : Type} [Fintype A] {l m : ℕ}
    (K : Site → Word A m → Law A) (p : ℝ → Sensor A 0 l) (V : Ω → A → ℝ) (σ : Ω)
    {x : ℝ} (hp : ∀ j a, HasDerivAt (fun t => ((p t).read σ (child m 0 j)).mass a)
      (rows l m V σ j a) x) (a : A) :
    HasDerivAt (fun t => ((one (p t) m K).output.read σ 0).mass a)
      (output m K (p x) V σ a) x :=
  output_deriv_rows K p σ (rows l m V σ) hp a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
