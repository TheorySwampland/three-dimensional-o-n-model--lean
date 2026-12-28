module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Shift

/-! # Polynomial descendants along one displacement

Every translated Taylor polynomial stays in the cyclic subspace of the
same direction. This keeps the radius of a transfer step independent
of the truncation degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Jet

open Grading.Shift

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {T : Module.End ℝ E} {x y : E} {V : Submodule ℝ E}

def orbit (T : Module.End ℝ E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun n : ℕ => (T^n) x)

theorem orbit_mem (T : Module.End ℝ E) (x : E) : x ∈ orbit T x :=
  Submodule.subset_span ⟨0, by simp⟩

theorem orbit_le (hx : x ∈ V) (hT : ∀ w ∈ V, T w ∈ V) : orbit T x ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  change (T^n) x ∈ V
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hT _ ih

theorem orbit_map (hy : y ∈ orbit T x) : T y ∈ orbit T x := by
  refine (show orbit T x ≤ (orbit T x).comap T from ?_) hy
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,rfl⟩
  exact Submodule.subset_span ⟨n+1, by dsimp only; rw [pow_succ', mul_apply_eq_comp]⟩

theorem power_mem (n : ℕ) (hy : y ∈ orbit T x) : (T^n) y ∈ orbit T x := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact orbit_map ih

theorem trunc_mem (s : ℝ) (n : ℕ) (hy : y ∈ orbit T x) :
    trunc (s • T) n y ∈ orbit T x := by
  have hpow (k : ℕ) : ((s • T)^k) y ∈ orbit T x := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.smul_apply]
      exact (orbit T x).smul_mem _ (orbit_map ih)
  rw [trunc, LinearMap.sum_apply]
  apply (orbit T x).sum_mem
  intro k _
  rw [term, LinearMap.smul_apply]
  exact (orbit T x).smul_mem _ (hpow k)

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
