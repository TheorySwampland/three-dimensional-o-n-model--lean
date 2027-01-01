module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Result

/-! Smoothness of the fixed response on an arbitrary real parameter space. -/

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
    {Ω₀ : E → Point 2 → ℝ}

def path (Ω₀ : E → Point 2 → ℝ) (g : Response.Signal) (x : E × ℝ) :=
  Ω₀ x.1 + x.2 • (⇑g : Point 2 → ℝ)

theorem path_family (h : ContDiff ℝ ∞ (Function.uncurry Ω₀)) (g : Response.Signal) :
    Family (path Ω₀ g) :=
  ((Family.joint h).pre contDiff_fst).add (Response.bounded.pre
    (show ContDiff ℝ ∞ (fun x : E × ℝ => x.2 • g) from
      contDiff_snd.smul contDiff_const))

def responsePath (F : Frame) (w : Window) (Ω₀ : E → Point 2 → ℝ)
    (g : Response.Signal) (z : Site) (x : E × ℝ) :=
  F.pair w.u w.v z (F.source (cut w.f) (path Ω₀ g x)) (path Ω₀ g x)

theorem path_smooth (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (h : ContDiff ℝ ∞ (Function.uncurry Ω₀)) (g : Response.Signal) (z : Site) :
    ContDiff ℝ ∞ (responsePath F w Ω₀ g z) :=
  Response.paired hν hρ hA (cut_smooth _).continuous (cut_compact hf)
    (path_family h g) w.u w.v z

theorem responsePath_eq (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (h : ContDiff ℝ ∞ (Function.uncurry Ω₀)) (g : Response.Signal) (z : Site) (x : E) :
    F.response w.u w.v z (cut w.f) (Ω₀ x) g =
      fderiv ℝ (responsePath F w Ω₀ g z) (x,0) (0,1) := by
  have hd : HasDerivAt (fun r : ℝ => (x,r)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' (0:ℝ))
  exact (((path_smooth hν hρ hA hf h g z).differentiable (by simp) (x,0)).hasFDerivAt.comp_hasDerivAt 0 hd).deriv

end Parameter

theorem smooth_fixed (F : Frame) (w : Window) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : E → Point 2 → ℝ}
    (hΩ : ContDiff ℝ ∞ (Function.uncurry Ω)) (g : Response.Signal) (i : Fin 3) :
    ContDiff ℝ ∞ (fun v => read F w (Ω v) g i) := by
  unfold read
  refine ContDiff.sum (fun z _ => contDiff_const.mul ?_)
  simp_rw [Parameter.responsePath_eq hν hρ hA hf hΩ]
  exact ((contDiff_infty_iff_fderiv.mp (Parameter.path_smooth hν hρ hA hf hΩ g z)).2.comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
