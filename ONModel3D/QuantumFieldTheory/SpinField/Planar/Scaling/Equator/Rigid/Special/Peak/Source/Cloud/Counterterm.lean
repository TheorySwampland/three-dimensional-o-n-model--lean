module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
import Mathlib.Tactic.Linarith

/-! For fixed positive scalar and magnetic holes, each corrected
two-point reading converges on the original filter. The magnetic
counterterms have already been expressed in the limiting unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Mixed (Table)
open Stress.Fixed
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov)

variable {R M r s c d : ℝ} {F : ℕ → Frame} {p q : ℕ → Site} {x y : Point 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

def corrected (F : Frame) (X : Observable) (f : Point 2 → ℝ) (p : Site) (r s c : ℝ) :=
  shield F X none p r f - c • shield F X (some 0) p s f

def combined {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ) (x y : Point 2)
    (r s c d : ℝ) :=
  (connected A f none none x y r r - d * connected A f none (some 0) x y r s) -
    c * (connected A f (some 0) none x y s r - d * connected A f (some 0) (some 0) x y s s)

variable (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Background R M (g i)) (hg : tracks u g f)

include h he hg

theorem corrected_limit (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (hp : Tendsto (fun i => (F i).position (p i)) u (𝓝 x))
    (hq : Tendsto (fun i => (F i).position (q i)) u (𝓝 y))
    (hd : 8*r < dist x y) (c d : ℝ) :
    Tendsto (fun i => cov (F i) (g i) (corrected (F i) (X i) (g i) (p i) r s c)
      (corrected (F i) (X i) (g i) (q i) r s d)) u (𝓝 (combined A f x y r s c d)) := by
  have h₁ := connected_limit A h he hg none none hr hr hp hq (by linarith only [hd])
  have h₂ := connected_limit A h he hg none (some 0) hr hs hp hq (by linarith only [hd,hsr])
  have h₃ := connected_limit A h he hg (some 0) none hs hr hp hq (by linarith only [hd,hsr])
  have h₄ := connected_limit A h he hg (some 0) (some 0) hs hs hp hq (by linarith only [hd,hsr])
  obtain ⟨_,_,hb⟩ := h.price
  refine ((h₁.sub (h₂.const_mul d)).sub ((h₃.sub (h₄.const_mul d)).const_mul c)).congr' ?_
  filter_upwards [he,h.smooth,hb 1 one_pos] with i hi hρ hx
  have hf := hi.1.compact
  have hw := Frame.covered_weight hρ hf
  have hv := shield_bounded hρ hf hx.1
  exact (cov_difference hw (hv none _ _) (hv none _ _) (hv (some 0) _ _) (hv (some 0) _ _)
    c d).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
