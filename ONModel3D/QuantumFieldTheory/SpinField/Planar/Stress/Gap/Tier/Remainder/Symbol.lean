module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Polynomial

/-! # Differentiating a finite orbit of the flux rotations

All derivatives are tested with real linear functionals. Coordinates
on a finite invariant subspace then give an actual finite expansion
of the differentiated angular factor, without any topology on the
ambient tower. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {V W : Submodule ℝ E} {M : Space → Space → Module.End ℝ E}
    {S T : Space → Module.End ℝ E} {x : E}

structure Symbol (V : Submodule ℝ E) (M : Space → Space → Module.End ℝ E)
    (S : Space → Module.End ℝ E) : Prop where
  closed : ∀ z ≠ 0, ∀ y ∈ V, S z y ∈ V
  analytic : ∀ z ≠ 0, ∀ y ∈ V, ∀ l : E →ₗ[ℝ] ℝ, AnalyticAt ℝ (fun w => l (S w y)) z
  derivative : ∀ z ≠ 0, ∀ y ∈ V, ∀ l : E →ₗ[ℝ] ℝ, ∀ u,
    fderiv ℝ (fun w => l (S w y)) z u =
      ‖z‖⁻¹ * (l (S z (M z u y)) - l (M z u (S z y)))

theorem Symbol.one (V : Submodule ℝ E) (M : Space → Space → Module.End ℝ E) :
    Symbol V M (fun _ => 1) := by
  refine ⟨fun _ _ _ hx => hx,fun _ _ _ _ _ => analyticAt_const,?_⟩
  intro z _ y _ l u
  simp

theorem Symbol.add (h : Symbol V M S) (k : Symbol V M T) :
    Symbol V M (fun w => S w + T w) := by
  refine ⟨fun _ hz _ hy => V.add_mem (h.closed _ hz _ hy) (k.closed _ hz _ hy), ?_, ?_⟩
  · intro z hz y hy l
    simp only [LinearMap.add_apply,map_add]
    exact (h.analytic _ hz _ hy l).add (k.analytic _ hz _ hy l)
  intro z hz y hy l u
  simp only [LinearMap.add_apply,map_add]
  rw [fderiv_fun_add (h.analytic _ hz _ hy l).differentiableAt
    (k.analytic _ hz _ hy l).differentiableAt,add_apply,h.derivative _ hz _ hy,
    k.derivative _ hz _ hy]
  ring

theorem Symbol.scale (h : Symbol V M S) (b : ℝ) : Symbol V M (fun w => b • S w) := by
  refine ⟨fun _ hz _ hy => V.smul_mem b (h.closed _ hz _ hy), ?_, ?_⟩
  · intro z hz y hy l
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
    exact analyticAt_const.mul (h.analytic _ hz _ hy l)
  intro z hz y hy l u
  simp only [LinearMap.smul_apply,map_smul]
  change fderiv ℝ (b • fun w => l (S w y)) z u = _
  rw [fderiv_const_smul_field,Pi.smul_apply,smul_apply,h.derivative _ hz _ hy]
  simp only [smul_eq_mul]
  ring

theorem Symbol.angular [FiniteDimensional ℝ V] (h : Symbol V M S)
    (hV : V ≤ W) (hx : x ∈ V)
    (hm : ∀ z ≠ 0, ∀ u, ∀ y ∈ V, M z u y ∈ V)
    (hanti : ∀ z ≠ 0, ∀ u, S z (M z u x) = -M z u (S z x)) :
    Nonempty (Angular W S M x) := by
  let n := Module.finrank ℝ V
  let b : Module.Basis (Fin n) ℝ V := Module.finBasis ℝ V
  choose l hl using fun i => (b.coord i).exists_extend
  have he (y : E) (hy : y ∈ V) : (∑ i, l i y • (b i : E)) = y := by
    let v : V := ⟨y,hy⟩
    have hv (i) : l i y = b.repr v i := DFunLike.congr_fun (hl i) v
    simp_rw [hv]
    have hu := congrArg V.subtype (b.sum_repr v)
    simpa only [map_sum,map_smul] using! hu
  refine ⟨⟨n,fun i => b i,fun i => hV (b i).property,
    fun i z => l i (S z x),fun i z hz => h.analytic z hz _ hx _,?_,?_⟩⟩
  · intro z hz
    exact he _ (h.closed z hz _ hx)
  intro z hz u
  have hterm (i) :
      fderiv ℝ (fun w => l i (S w x)) z u = -(2/‖z‖) * l i (M z u (S z x)) := by
    rw [h.derivative _ hz _ hx, hanti _ hz, map_neg]
    ring
  simp_rw [hterm,mul_smul,← Finset.smul_sum]
  rw [he _ (hm _ hz _ _ (h.closed _ hz _ hx))]

end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
