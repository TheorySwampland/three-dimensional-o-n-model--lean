module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Heat

/-! The rank of a closed energy band is locally constant on a dense
set. We compare two Gram matrices of continuous spectral functions
of the heat operator, without identifying different Hilbert spaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family

open Submodule Set Module Filter Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

include h

theorem norm_continuous (i : I) : Continuous (fun x => ‖u x i‖) := by
  have hh := h.moments 0 i i
  simp only [pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq] at hh
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hh.sqrt

variable [BaireSpace X] [∀ x, CompleteSpace (E x)]

theorem regular_low (L : ℝ) :
    Dense {x | ∀ᶠ y in 𝓝 x,
      finrank ℝ (low (T y) (C y) L) = finrank ℝ (low (T x) (C x) L)} := by
  let M := L + 1
  have hl : L < M := lt_add_one _
  let : ∀ x, FiniteDimensional ℝ (band (T x) L) := fun x => h.finite x L
  let : ∀ x, FiniteDimensional ℝ (band (T x) M) := fun x => h.finite x M
  choose A ha using fun x =>
    (h.heat x).filter_band (L := M) (f := cutoff L M) fun _ => cutoff_support
  let w := fun x i => A x (u x i)
  let B := fun x => (LinearMap.id - (A x).toLinearMap : E x →ₗ[ℝ] E x)
  have hw (x : X) : FiniteDimensional ℝ (span ℝ (range (w x))) := (ha x).finite (u x)
  have hk (x : X) : span ℝ (range (w x)) ⊓ LinearMap.ker (B x) = low (T x) (C x) L :=
    cutoff_kernel hl (h.heat x) (ha x) (h.closed x) (h.invariant x) (h.mem x) (h.separates x)
  have hf := cutoff_continuous L M
  have hg := hf.sub (hf.mul hf)
  have hc (i j : I) : Continuous (fun x => ⟪w x i,w x j⟫_ℝ) :=
    Cut.continuous_pair h.heat (h.norm_continuous i) (h.norm_continuous j)
      (fun n => h.moments n i j) hf (fun x => (ha x).acts _) hf (fun x => (ha x).acts _)
  have hb (i j : I) : Continuous (fun x => ⟪B x (w x i),B x (w x j)⟫_ℝ) :=
    Cut.continuous_pair h.heat (h.norm_continuous i) (h.norm_continuous j)
      (fun n => h.moments n i j) hg (fun x => residual_acts (ha x) _)
        hg (fun x => residual_acts (ha x) _)
  refine (Rank.kernel w B hw hc hb).mono fun x hx => ?_
  filter_upwards [hx] with y hy
  rwa [hk, hk] at hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
