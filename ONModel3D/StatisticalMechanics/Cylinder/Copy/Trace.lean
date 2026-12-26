module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Block
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Coefficient
import Mathlib.Tactic

/-! Restriction to a momentum block extracts a finite Fourier
coefficient of the internally twisted translation trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open LinearMap (trace)
open Spectral (level)

theorem finite_sub {M : Type*} [AddCommMonoid M] [Module ℂ M] [Module.Finite ℂ M]
    (P : Submodule ℂ M) : Module.Finite ℂ P := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  exact Module.Finite.of_injective P.subtype Subtype.val_injective

theorem trace_proj {M : Type*} [AddCommMonoid M] [Module ℂ M] [Module.Finite ℂ M]
    {P : Submodule ℂ M} {Q : Module.End ℂ M} (hQ : LinearMap.IsProj P Q)
    (A : Module.End ℂ M) (hA : ∀ x ∈ P, A x ∈ P) :
    trace ℂ P (A.restrict hA) = trace ℂ M (A * Q) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  let q := Q.codRestrict P hQ.map_mem
  let g := A.comp P.subtype
  have he : q.comp g = A.restrict hA :=
    LinearMap.ext fun v => Subtype.ext (hQ.map_id _ (hA _ v.property))
  rw [← he,LinearMap.trace_comp_comm']
  rfl

variable {N L : ℕ+} {β b E : ℝ}

theorem finite_block (N L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ) (p : Option Momentum) :
    Module.Finite ℂ (block N L β b E p) := by
  have := Spectral.finite_level N L β hb E
  exact finite_sub (block N L β b E p)

theorem trace_restricted (hb : 0 < b) (g : GroupO N) (k : Momentum) :
    trace ℂ _ (restricted N L β b E (some k) g) =
      coeff (reduce L k) (fun y =>
        trace ℂ _ (Character.action N L β b E g * pull N L β b E y)) := by
  have := Spectral.finite_level N L β hb E
  refine Eq.trans ?_ (coeff_trace_mul (M := level N L β b E) (pull N L β b E) (reduce L k)
    (Character.action N L β b E g)).symm
  exact trace_proj (M := level N L β b E) (block_proj N L β b E k)
    (Character.action N L β b E g) (fun _ hv => action_mem g hv)

theorem trace_none (hb : 0 < b) (g : GroupO N) :
    trace ℂ _ (restricted N L β b E none g) =
      trace ℂ _ (Character.action N L β b E g) := by
  have := Spectral.finite_level N L β hb E
  have hp : LinearMap.IsProj (block N L β b E none) (1 : Module.End ℂ (level N L β b E)) :=
    ⟨(fun _ _ h => nomatch h),fun _ _ => rfl⟩
  exact trace_proj (M := level N L β b E) hp
    (Character.action N L β b E g) (fun _ hv => action_mem g hv)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
