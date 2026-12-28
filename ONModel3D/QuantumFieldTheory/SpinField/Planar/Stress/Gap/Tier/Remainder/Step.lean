module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Unit

/-! # Angular derivatives from the rotation brackets

For each displacement the derivative of the rotation generator is
its commutator with the tangent rotation, divided by the radius. The
same formula holds for every polynomial of that generator. On a fixed
spin level the half turn anticommutes with the tangent rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V W : Submodule ℝ E}
    {x : E} {m : ℕ} {z : Space} {P : Space → Module.End ℝ E}

def axis (A : Action E) (z : Space) := along A (normal z)

def tangent (A : Action E) (z u : Space) := along A (axialCross (normal z) u)

def rotation (A : Action E) (m : ℕ) (z : Space) := rotor m (axis A z)

theorem tangent_commutator (h : A.Law) (hz : z ≠ 0) (u : Space) (x : E) :
    axis A z (tangent A z u x) - tangent A z u (axis A z x) =
      along A (u - ⟪normal z,u⟫_ℝ • normal z) x := by
  rw [axis,tangent,bracket h,cross_twice (normal_length hz),along_sub,along_sub,
    LinearMap.sub_apply,LinearMap.sub_apply,neg_sub]

private theorem entry_sum (A : Action E) (w : Space) (y : E) (l : E →ₗ[ℝ] ℝ) :
    l (along A w y) = ∑ i : Fin 3, w i * (l.comp (A.T i)) y := by
  simp only [along,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,smul_eq_mul,LinearMap.comp_apply]

theorem Symbol.step (p : Symbol V (tangent A) P) (h : A.Law)
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) :
    Symbol V (tangent A) (fun w => axis A w * P w) := by
  refine ⟨fun z hz y hy => along_mem hv _ _ (p.closed _ hz _ hy), ?_, ?_⟩
  · intro z hz y hy l
    simp only [mul_apply_eq_comp,axis,entry_sum]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (component_analytic hz i).mul (p.analytic _ hz _ hy _)
  intro z hz y hy l u
  let Q (i : Fin 3) := l.comp (A.T i)
  let f (i : Fin 3) (w : Space) := normal w i * Q i (P w y)
  have hf (i : Fin 3) : DifferentiableAt ℝ (f i) z :=
    (component_analytic hz i).differentiableAt.mul (p.analytic _ hz _ hy _).differentiableAt
  have hd (i : Fin 3) : fderiv ℝ (f i) z u =
      ‖z‖⁻¹ * ((u i - ⟪normal z,u⟫_ℝ * normal z i) * Q i (P z y) +
        normal z i * Q i (P z (tangent A z u y)) -
        normal z i * Q i (tangent A z u (P z y))) := by
    unfold f
    rw [fderiv_fun_mul (component_analytic hz i).differentiableAt
      (p.analytic _ hz _ hy (Q i)).differentiableAt,add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,component_deriv hz,p.derivative _ hz _ hy]
    ring
  have he : (fun w => l ((axis A w * P w) y)) = fun w => ∑ i, f i w :=
    funext fun w => entry_sum A _ _ _
  rw [he,fderiv_fun_sum (A := f) (fun i _ => hf i),sum_apply]
  simp_rw [hd]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_apply_eq_comp,mul_apply_eq_comp]
  have hg := congrArg l (tangent_commutator h hz u (P z y))
  rw [map_sub,entry_sum] at hg
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hg
  unfold Q
  rw [← hg, ← entry_sum A (normal z), ← entry_sum A (normal z)]
  unfold axis
  ring

theorem power_symbol (h : A.Law) (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (n : ℕ) :
    Symbol V (tangent A) (fun w => (axis A w)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Symbol.one V (tangent A)
  | succ n ih => simpa only [pow_succ'] using ih.step h hv

theorem rotation_symbol (h : A.Law) (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hm : m ≤ 4) :
    Symbol V (tangent A) (rotation A m) := by
  have h₁ : Symbol V (tangent A) (axis A) := by simpa using power_symbol h hv 1
  have h₀ := Symbol.one V (tangent A)
  interval_cases m
  · exact h₀
  · exact h₁.scale 2
  · exact h₀.add ((power_symbol h hv 2).scale 2)
  · exact (h₁.scale (7/3)).add ((power_symbol h hv 3).scale (4/3))
  · exact (h₀.add ((power_symbol h hv 2).scale (8/3))).add ((power_symbol h hv 4).scale (2/3))

theorem angular [FiniteDimensional ℝ V] (h : A.Law) (hb : A.Radial B)
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hs : ∀ y ∈ V, A.Spin m y)
    (hm : m ≤ 4) (hle : V ≤ W) (hx : x ∈ V) :
    Nonempty (Angular W (rotation A m) (tangent A) x) :=
  (rotation_symbol h hv hm).angular hle hx
    (fun _ _ _ => along_mem hv _) fun _ hz u =>
      perpendicular h hb hv hs hm (normal_length hz) (cross_perp _ u) hx

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
