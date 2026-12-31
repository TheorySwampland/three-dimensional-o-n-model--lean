module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Fixed
import Mathlib.Tactic.Linarith

/-! Allow both the radii and the shapes to differ from one
endpoint to the other. Each counterterm has its own spin mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open scoped Topology
open Mixed (Table)
open Stress.Fixed
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Insertion (cov)

structure Reading where
  scalar : Mask
  spin : Mask
  coefficient : ℝ

structure Fits (r : ℝ) (a : Reading) : Prop where
  scalar : Shape r a.scalar
  spin : ∃ s ≤ r, Shape s a.spin

variable {M r s : ℝ} {F : ℕ → Frame} {p q : ℕ → Site} {x y : Point 2} {a b : Reading}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

def corrected (F : Frame) (X : Observable) (f : Point 2 → ℝ) (p : Site) (a : Reading) :=
  probe F X none p a.scalar f - a.coefficient • probe F X (some 0) p a.spin f

def pair {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ) (x y : Point 2)
    (a b : Reading) :=
  (jointValue A f none none x y a.scalar b.scalar -
    b.coefficient * jointValue A f none (some 0) x y a.scalar b.spin) -
    a.coefficient * (jointValue A f (some 0) none x y a.spin b.scalar -
      b.coefficient * jointValue A f (some 0) (some 0) x y a.spin b.spin)

def standard (r s c : ℝ) : Reading := ⟨cut r,cut s,c⟩

theorem standard_fits {c : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) :
    Fits r (standard r s c) := ⟨round hr,s,hsr,round hs⟩

theorem pair_limit (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Applied M (g i)) (hg : tracks u g f)
    (ha : Fits r a) (hb : Fits s b)
    (hp : Tendsto (fun i => (F i).position (p i)) u (𝓝 x))
    (hq : Tendsto (fun i => (F i).position (q i)) u (𝓝 y))
    (hd : 8*r + 8*s < dist x y) :
    Tendsto (fun i => cov (F i) (g i) (corrected (F i) (X i) (g i) (p i) a)
      (corrected (F i) (X i) (g i) (q i) b)) u (𝓝 (pair A f x y a b)) := by
  obtain ⟨_,hu,ha'⟩ := ha.spin
  obtain ⟨_,hv,hb'⟩ := hb.spin
  have h₁ := joint_limit A h he hg none none ha.scalar hb.scalar hp hq hd
  have h₂ := joint_limit A h he hg none (some 0) ha.scalar hb' hp hq (by linarith only [hd,hv])
  have h₃ := joint_limit A h he hg (some 0) none ha' hb.scalar hp hq (by linarith only [hd,hu])
  have h₄ := joint_limit A h he hg (some 0) (some 0) ha' hb' hp hq (by linarith only [hd,hu,hv])
  obtain ⟨_,_,hc⟩ := h.price
  refine ((h₁.sub (h₂.const_mul b.coefficient)).sub
    ((h₃.sub (h₄.const_mul b.coefficient)).const_mul a.coefficient)).congr' ?_
  filter_upwards [he,h.smooth,hc 1 one_pos] with i hi hρ hx
  have hf := hi.compact.choose_spec.1.compact
  have hw := Frame.covered_weight hρ hf
  exact (cov_difference hw (ha.scalar.probe_bounded hρ hf hx.1 none _)
    (hb.scalar.probe_bounded hρ hf hx.1 none _) (ha'.probe_bounded hρ hf hx.1 (some 0) _)
    (hb'.probe_bounded hρ hf hx.1 (some 0) _) a.coefficient b.coefficient).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
