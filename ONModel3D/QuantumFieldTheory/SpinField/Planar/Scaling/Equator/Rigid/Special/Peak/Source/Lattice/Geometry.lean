module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
import Mathlib.Tactic.Positivity

/-! Stability of the absolute source, the angular factors and the
volume normalization under simultaneous motion of all parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

variable {ι : Type*} {l : Filter ι} {τ σ r : ι → ℝ} {v w : ι → Point 2}
    {t s u : ℝ} {x y : Point 2}

theorem curvature_limit (hs : Tendsto σ l (𝓝 s)) (hx : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => Q (σ i) (v i)) l (𝓝 (Q s x)) :=
  hs.mul ((Equator.Quiet.Sphere.smooth_radius.continuous.tendsto x).comp hx |>.div_const 4)

theorem coordinate_limit (hs : Tendsto σ l (𝓝 s)) (hx : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => atPoint (σ i) (v i)) l (𝓝 (atPoint s x)) :=
  hs.sqrt.neg.smul hx

theorem length_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hu : Tendsto r l (𝓝 u)) (hy : Tendsto w l (𝓝 y)) (hp : 0 < s) :
    Tendsto (fun i => lengthLog (τ i) (σ i) (v i) (r i) (w i)) l
      (𝓝 (lengthLog t s x u y)) := by
  have hq := curvature_limit hs hx
  have ha := Q_nonneg hp.le x
  have hb := U_pos hp.le x u
  have hU : Tendsto (fun i => U (σ i) (v i) (r i)) l (𝓝 (U s x u)) :=
    (hq.const_add 1).div (((hu.pow 2).mul hq).const_add 1) (by positivity)
  have hw := ((ht.rexp.mul hU).inv₀ (by positivity)).smul hy
  exact (ht.add (hU.log hb.ne')).add
    (((curvature_limit hs (hw.add (hu.smul hx))).const_add 1).log (D_pos hp.le _).ne')

theorem outer_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hu : Tendsto r l (𝓝 u)) (hp : 0 < s) (h₀ : 0 ≤ u)
    (n : ℝ) :
    Tendsto (fun i => outer (τ i) (σ i) n (v i) (r i)) l (𝓝 (outer t s n x u)) := by
  have hq := curvature_limit hs hx
  have hd := Q_nonneg hp.le x
  have hD := hq.const_add 1
  have hJ := hD.div ((hu.mul hq).const_add 1) (by positivity)
  have ha : Tendsto (fun i => chartScale (τ i) (σ i) (v i)) l (𝓝 (chartScale t s x)) :=
    (ht.add (hD.log (D_pos hp.le x).ne')).rexp.div hs.sqrt (Real.sqrt_pos.mpr hp).ne'
  have h₁ (t s : ℝ) (x : Point 2) (u : ℝ) (h : 0 < s) :
      probeFactor t s x u = (chartScale t s x / (1 + u * Q s x)^2)⁻¹ ^ 3 := by
    rw [probeFactor, multiplier, denominator_self, quadratic_atPoint h.le]
  have h₂ := chartScale_pos t hp x
  have hh := ((ha.div (((hu.mul hq).const_add 1).pow 2) (by positivity)).inv₀ (by positivity)).pow 3
  rw [outer, h₁ t s x u hp]
  refine ((((Cap.window_smooth n).continuous.tendsto _).comp (coordinate_limit hs hx)).mul
    ((((ht.const_mul 6).rexp).mul (hJ.pow 6)).mul hh)).congr' ?_
  filter_upwards [hs.eventually_const_lt hp] with i hi
  rw [outer, h₁ _ _ _ _ hi]
  rfl

theorem vector_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hy : Tendsto w l (𝓝 y)) (hp : 0 < s) :
    Tendsto (fun i => b (τ i) (σ i) (v i) ⬝ᵥ w i) l (𝓝 (b t s x ⬝ᵥ y)) := by
  have hd := (curvature_limit hs hx).const_add 1
  have hb : Tendsto (fun i => b (τ i) (σ i) (v i)) l (𝓝 (b t s x)) :=
    ((hs.mul ht.neg.rexp).div (hd.const_mul 4) (mul_pos (by norm_num) (D_pos hp.le x)).ne').smul hx
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp hb j).mul (tendsto_pi_nhds.mp hy j)

def distanceSq (t s : ℝ) (x : Point 2) (u : ℝ) (y : Point 2) :=
  s * radius y ^ 2 / (exp (lengthLog t s x u 0) * exp (lengthLog t s x u y))

theorem distanceSq_limit (ht : Tendsto τ l (𝓝 t)) (hs : Tendsto σ l (𝓝 s))
    (hx : Tendsto v l (𝓝 x)) (hu : Tendsto r l (𝓝 u)) (hy : Tendsto w l (𝓝 y)) (hp : 0 < s) :
    Tendsto (fun i => distanceSq (τ i) (σ i) (v i) (r i) (w i)) l (𝓝 (distanceSq t s x u y)) :=
  (hs.mul ((Equator.Quiet.Sphere.smooth_radius.continuous.tendsto y).comp hy)).div
    ((length_limit ht hs hx hu tendsto_const_nhds hp).rexp.mul
      (length_limit ht hs hx hu hy hp).rexp) (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
