module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window
public import Mathlib.LinearAlgebra.Projection

/-!
# A local charge as a linear functional of centered velocity

The linear extension is used only on smooth velocities. A single
fixed cutoff works for the entire finite-dimensional family of
conformal velocities, including their translated expressions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

variable {Y : ι → PointSource n} {W' : Point 2 → Point 2} {i : Fin m} {p : Point 2}
    {r : ℝ}

def fields : Submodule ℝ (Point 2 → Point 2) where
  carrier := {F | ContDiff ℝ ∞ F}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Point 2 => (0 : Point 2))
    exact contDiff_const
  add_mem' {V W} hV hW := by
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    exact hV.add hW
  smul_mem' c V hV := by
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ (fun x => c • V x)
    exact ContDiff.const_smul c hV

theorem velocity_add (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W')
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (h₁ : Flat y g) :
    charge H τ l y (V+W') g = charge H τ l y V g + charge H τ l y W' g := by
  unfold charge
  rw [← integral_add (integrable (τ := τ) (l := l) hH hy hV hg hc h₁)
    (integrable (τ := τ) (l := l) hH hy hW hg hc h₁)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [T, weight, Pi.add_apply, mul_add, add_div, add_mul, Finset.sum_add_distrib]

theorem velocity_smul (a : ℝ) : charge H τ l y (a • V) g = a • charge H τ l y V g := by
  simp only [charge, T, weight, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, Finset.mul_sum]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem linear (hH : PointSource.Joint ν Y H) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → ι)
    (hy : Function.Injective y) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (h₁ : Flat y g) (p : Point 2) :
    ∃ f : (Point 2 → Point 2) →ₗ[ℝ] ℝ, ∀ V : Point 2 → Point 2,
      ContDiff ℝ ∞ V → f V = charge H τ l y (fun x => V (x-p)) g := by
  let L : fields →ₗ[ℝ] ℝ := {
    toFun V := charge H τ l y (fun x => V.val (x-p)) g
    map_add' V W := velocity_add hH hy
      ((show ContDiff ℝ ∞ V.val from V.property).comp (contDiff_id.sub contDiff_const))
      ((show ContDiff ℝ ∞ W.val from W.property).comp (contDiff_id.sub contDiff_const)) hg hc h₁
    map_smul' a V := velocity_smul (V := fun x => V.val (x-p)) a }
  obtain ⟨M,hM⟩ := fields.exists_isCompl
  refine ⟨L.comp (fields.projectionOnto M hM), fun V hV => ?_⟩
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hM (show V ∈ fields from hV)]
  rfl

structure Isolates (y : Config 2 m) (i : Fin m) (g : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  here : g =ᶠ[𝓝 (y i)] fun _ => 1
  there : ∀ j, j ≠ i → g =ᶠ[𝓝 (y j)] fun _ => 0

variable {f g' : Point 2 → ℝ}

theorem Isolates.flat (h : Isolates y i g) : Flat y g := by
  intro j
  by_cases hj : j = i
  · subst j
    exact ⟨1, h.here⟩
  exact ⟨0, h.there j hj⟩

theorem Isolates.agree (h : Isolates y i g) (h' : Isolates y i g') (j : Fin m) :
    g =ᶠ[𝓝 (y j)] g' := by
  by_cases hj : j = i
  · subst j
    exact h.here.trans h'.here.symm
  exact (h.there j hj).trans (h'.there j hj).symm

open Visitor.Global (scaled scaled_compact scaled_smooth window_center window_zero)

theorem isolated (i : Fin m) (hr : 0 < r)
    (hsep : ∀ j, j ≠ i → 2*r < radius (y j - y i)) :
    Isolates y i (scaled (y i) r) :=
  ⟨scaled_smooth .., scaled_compact _ hr, window_center _ hr, fun j hj =>
    window_zero hr (hsep j hj)⟩

theorem isolated_small (hy : Function.Injective y) (i : Fin m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Isolates y i (scaled (y i) t) := by
  have hl : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, j ≠ i → 2*t < radius (y j - y i) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun _ hne => (hne hj).elim
    exact (hl.eventually_lt_const (Geometry.radius_pos (sub_ne_zero.mpr (hy.ne hj)))).mono
      fun _ ht _ => ht
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  exact isolated i ht' ht

theorem Empty.equal (h : Empty H τ) (hH : PointSource.Joint ν Y H) (l : Fin m → ι)
    (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hf : Isolates y i f) (hg : Isolates y i g) :
    charge H τ l y V f = charge H τ l y V g :=
  h.congr hH l hy hV hk hf.smooth hf.compact hf.flat hg.smooth hg.compact (hf.agree hg)

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
