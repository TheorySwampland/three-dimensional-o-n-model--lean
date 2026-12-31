module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Bend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! A moving secant along the physical sequence determines
the derivative in any bounded smooth logarithmic direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity window Whole)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d R : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l t : ℕ → ℝ} {φ : ℝ → ℝ} {L : Point 2 → ℝ}

def variation {m : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν m X) (φ : ℝ → ℝ)
    (d : ℝ) (L D : Point 2 → ℝ) (y : Point 2) :=
  Tangent.change A φ (intensity d L) (delta d L D 0) L y +
    Tangent.optical A φ (intensity d L) L D y

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem physical {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ → X} {q : X} {D : X → Point 2 → ℝ}
    (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (hs : Tendsto s u (𝓝 q))
    (hb : ∀ᶠ i in u, ∀ z, |D (s i) z| ≤ R)
    (ht : Tendsto t u (𝓝 0)) (hn : ∀ᶠ i in u, t i ≠ 0) :
    Tendsto (fun i => (sample (F i) (a i) (l i) d (L+t i • D (s i)) y i -
      sample (F i) (a i) (l i) d L y i)/t i) u (𝓝 (variation A φ d L (D q) y)) := by
  have hz := sites h hρ hl.continuous hy
  have hm : Tangent.Trace u F (fun i => Lattice.siteAt (F i) y)
      (fun i => D (s i)) y (D q) :=
    ⟨(hd.continuous.tendsto (q,0)).comp (hs.prodMk_nhds tendsto_const_nhds),
      (hd.continuous.tendsto (q,y)).comp (hs.prodMk_nhds hz.center)⟩
  obtain ⟨κ,hκ,_,hc⟩ := path h.setup.large hz.center hs ht hp hl hd hb
  refine (Tangent.total h A hz hκ hc hm ht hn).congr fun i => ?_
  rw [← window_affine,secant]
  rfl

theorem derivative (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0)
    {D : Point 2 → ℝ} (hd : ContDiff ℝ 1 D) (hb : ∀ q, |D q| ≤ R) :
    HasDerivAt (fun t : ℝ => Optics.result A φ d (L+t • D) 0 y)
      (variation A φ d L D y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,← div_eq_inv_mul]
  let slope (i : ℕ) (t : ℝ) := (sample (F i) (a i) (l i) d (L+t • D) y i -
    sample (F i) (a i) (l i) d L y i)/t
  refine approach h.setup.large (f := slope) ?_ ?_
  · intro t _
    have hj := perturb hp hl.continuous hd.continuous hb t
    exact ((sample_limit h A hρ hj (hl.add (hd.const_smul t)) hy).sub
      (sample_limit h A hρ hp hl hy)).div_const t
  intro s hs
  obtain ⟨hs',hn⟩ := tendsto_nhdsWithin_iff.mp hs
  exact physical h A hρ (D := fun _ : ℝ => D) (s := 0) (q := 0)
    hp hl hy (hd.comp contDiff_snd) tendsto_const_nhds (Eventually.of_forall fun _ => hb) hs' hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
