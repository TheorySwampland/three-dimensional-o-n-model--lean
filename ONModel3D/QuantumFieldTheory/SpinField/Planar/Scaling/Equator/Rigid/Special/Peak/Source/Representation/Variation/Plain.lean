module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inner truncation does not alter the limiting slope. At the two zero values the optical term cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

variable (h : Cloud.Route u F ν a q x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)

def slope (P : Motion.LengthPair) (L D : Point 2 → ℝ) (y : Point 2) :=
  deriv (fun t : ℝ => P (L+t • D) 0 y) 0

theorem optical_zero (hy : D y = 0) (h₀ : D 0 = 0) :
    Tangent.optical A φ (intensity d L) L D y = 0 := by
  have he : Cloud.compactPair A φ (intensity d L) (L+D) 0 y =
      Cloud.compactPair A φ (intensity d L) (L-D) 0 y := by
    unfold Cloud.compactPair
    congr 1
    funext w
    simp only [Cloud.fixedPair,Pi.add_apply,Pi.sub_apply,hy,h₀,add_zero,sub_zero]
  rw [Tangent.optical,he,sub_self,zero_div]

include h hρ

theorem slope_limit (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hy : 20000000 ≤ ‖y‖) (hd : SmoothTest D) (h₀ : D 0 = 0)
    (hr : ∀ p, D p ≠ 0 → ‖p‖ ≤ 1) (hc : Tendsto c u (𝓝 0)) (hpos : ∀ i, 0 < c i) :
    Tendsto (fun i => Tangent.effect (F i) (a i) (l i) (l i) (Lattice.siteAt (F i) y)
      (window (intensity d L) i) (test (delta d L D 0) c i) L)
      u (𝓝 (slope (Optics.result A φ d) L D y)) := by
  have hn : y ≠ 0 := norm_pos_iff.mp (by linarith only [hy])
  have hv (p) (h' : 1 < ‖p‖) : D p = 0 := Classical.byContradiction fun e => h'.not_ge (hr p e)
  have hs := Surface.sites h hρ hl.continuous hn
  have hm := (hs.center.norm.eventually_const_lt (by linarith only [hy] : 1 < ‖y‖)).mono
    (fun _ hi => hv _ hi)
  obtain ⟨κ,hκ,B,ha⟩ := along h.setup.large hs.center hp hl hd h₀ hm hc (.of_forall hpos)
  obtain ⟨R,hR⟩ := hd.2
  have he := (Surface.derivative h A hρ hp hl hn (hd.1.of_le (by simp)) hR).deriv
  rw [Surface.variation,optical_zero A (hv y (by linarith only [hy])) h₀,add_zero] at he
  rw [slope,he]
  exact Tangent.effect_limit h A hs hκ ha

omit hρ in
theorem estimates (T : Rate ν) (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (R : ℝ) :
    ∃ K ≥ (0:ℝ), ∃ c : ℕ → ℝ, Tendsto c u (𝓝 0) ∧ (∀ i, 0 < c i) ∧
      ∀ᶠ i in u, 4*l i ≤ c i ∧ ∀ w, ‖(F i).position w‖ ∈ Icc 10000000 R →
        ∀ y : Point 2, ‖y‖ ∈ Icc (c i) (Wall.span T) →
          |Wall.reading (F i) (a i) (l i) w (window (intensity d L) i) L y| ≤
            K * ‖y‖^(-(13/4:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := Wall.physical h T hp (fun _ => (exp_pos _).le)
    ((contDiff_const.mul hl).exp) hl.continuous (R := R)
  have ht := h.hole.const_mul 4
  rw [mul_zero] at ht
  refine ⟨K,hK,?_⟩
  obtain ⟨c,hc,hpos,he⟩ := slow h.setup.large (P := fun i s => 4*l i ≤ s ∧
    ∀ w, ‖(F i).position w‖ ∈ Icc 10000000 R → ∀ y : Point 2, ‖y‖ ∈ Icc s (Wall.span T) →
      |Wall.reading (F i) (a i) (l i) w (window (intensity d L) i) L y| ≤ K * ‖y‖^(-(13/4:ℝ)))
    (fun s hs => (ht.eventually_le_const hs).and (hk s hs))
  exact ⟨c,hc,hpos,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
