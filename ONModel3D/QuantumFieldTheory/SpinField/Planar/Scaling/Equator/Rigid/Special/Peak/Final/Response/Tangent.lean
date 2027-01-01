module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Regular
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The response occupies the last slot of the iterated derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω₀ : E → Point 2 → ℝ} {n : ℕ}

def pure (F : Frame) (w : Window) (Ω₀ : E → Point 2 → ℝ)
    (g : Response.Signal) (J : Site → ℝ) (i : Fin 3) (x : E × ℝ) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z * responsePath F w Ω₀ g z x

def tangent (H : E × ℝ → ℝ) (x : E) := fderiv ℝ H (x,0) (0,1)

def directions (v : Fin n → E) : Fin (n+1) → E × ℝ :=
  Fin.snoc (fun i => (v i,0)) (0,1)

omit [NormedSpace ℝ E] in
theorem directions_bound (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∀ i, ‖directions v i‖ ≤ 1 := by
  intro i
  cases i using Fin.lastCases with
  | last => simp [directions]
  | cast j => simpa [directions] using hv j

theorem derivative (H : E × ℝ → ℝ) (hH : ContDiff ℝ ∞ H) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (tangent H) x v =
      iteratedFDeriv ℝ (n+1) H (x,0) (directions v) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hd := (contDiff_infty_iff_fderiv.mp hH).2
  change iteratedFDeriv ℝ n (fun y => (fderiv ℝ H ∘ L) y (0,1)) x v = _
  rw [iteratedFDeriv_clm_apply_const_apply (hd.comp L.contDiff) (by simp),
    L.iteratedFDeriv_comp_right hd _ (by simp),iteratedFDeriv_succ_apply_right]
  simp [directions,L]

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hΩ : ContDiff ℝ ∞ (Function.uncurry Ω₀))
include hν hρ hA hf hΩ

theorem pure_smooth (g : Response.Signal) (J : Site → ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (pure F w Ω₀ g J i) := by
  unfold pure
  exact ContDiff.sum fun z _ => contDiff_const.mul (path_smooth hν hρ hA hf hΩ g z)

theorem tangent_eq (g : Response.Signal) (J : Site → ℝ) (i : Fin 3) :
    (fun v => readWeighted F w (Ω₀ v) g J i) = tangent (pure F w Ω₀ g J i) := by
  funext v
  have hd : HasDerivAt (fun r : ℝ => (v,r)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
  have hh := ((pure_smooth hν hρ hA hf hΩ g J i).differentiable (by simp)
    (v,0)).hasFDerivAt.comp_hasDerivAt 0 hd
  refine HasDerivAt.unique (f := fun r : ℝ => pure F w Ω₀ g J i (v,r)) ?_ hh
  unfold pure readWeighted
  refine HasDerivAt.fun_sum fun z _ => HasDerivAt.const_mul _ ?_
  rw [responsePath_eq hν hρ hA hf hΩ]
  exact ((path_smooth hν hρ hA hf hΩ g z).differentiable (by simp)
    (v,0)).hasFDerivAt.comp_hasDerivAt 0 hd

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
