module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Identity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite reading combines the affine response with both
endpoint drifts. On a fixed field it is exactly linear in the
direction, before taking any limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource cut cut_smooth cut_compact)
open Optics (intensity window Whole)
open Critical
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {L D V W : Point 2 → ℝ}

def reading (G : Frame) (a v w : ℝ) (z : Site) (f g L D : Point 2 → ℝ) :=
  Tangent.effect G a v w z f g L + Tangent.read G a v w z f L
    (Reference.speed G a (L 0)*f 0*D 0)
    (Reference.speed G a (L (G.position z))*f (G.position z)*D (G.position z)) 0

def sensor (G : Frame) (a l d : ℝ) (L D : Point 2 → ℝ) (y : Point 2) (i : ℕ) :=
  reading G a l l (Lattice.siteAt G y)
    (window (intensity d L) i) (window (delta d L D 0) i) L D

theorem window_compact {f : Point 2 → ℝ} (hf : Continuous f) (i : ℕ) :
    CompactSource (window f i) := by
  have hh : HasCompactSupport (window f i) :=
    (cut_compact (show (0:ℝ) < i+1 by positivity)).mul_left (f := f)
  exact ⟨(hf.mul (cut_smooth (i+1)).continuous).integrable_of_hasCompactSupport hh,hh⟩

theorem delta_zero (d : ℝ) (L D : Point 2 → ℝ) (x : Point 2) :
    delta d L D 0 x = intensity d L x * (-d*D x) := by rw [delta,ratio_zero]

theorem delta_continuous (hl : Continuous L) (hd : Continuous D) :
    Continuous (delta d L D 0) := by
  simp_rw [show delta d L D 0 = fun x => intensity d L x * (-d*D x)
    by funext x; exact delta_zero ..]
  exact (continuous_const.mul hl).rexp.mul (continuous_const.mul hd)

theorem sensor_linear {G : Frame} (hρ : 0 < G.ρ) (hA : IsBoundedObservable G.A)
    (hl : Continuous L) (hv : Continuous V) (hw : Continuous W)
    (a l d : ℝ) (y : Point 2) (i : ℕ) (s t : ℝ) :
    sensor G a l d L (s • V + t • W) y i =
      s * sensor G a l d L V y i + t * sensor G a l d L W y i := by
  have he : window (delta d L (s • V + t • W) 0) i =
      s • window (delta d L V 0) i + t • window (delta d L W 0) i := by
    funext z
    simp only [window,delta_zero,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  have hf := window_compact (show Continuous (intensity d L) from (continuous_const.mul hl).rexp) i
  have hg := window_compact (delta_continuous (d := d) hl hv) i
  have hk := window_compact (delta_continuous (d := d) hl hw) i
  have hs : CompactSource (s • window (delta d L V 0) i) :=
    ⟨hg.integrable.smul s,hg.compact.smul_left (f := fun _ => s)⟩
  have ht : CompactSource (t • window (delta d L W 0) i) :=
    ⟨hk.integrable.smul t,hk.compact.smul_left (f := fun _ => t)⟩
  let z := Lattice.siteAt G y
  have h₁ := Expansion.vary_add hρ hA hf hs ht L a l l z
  have h₂ := Expansion.vary_smul hρ hA hf hg L a l l z s
  have h₃ := Expansion.vary_smul hρ hA hf hk L a l l z t
  unfold sensor reading
  rw [he]
  unfold Tangent.effect
  unfold Expansion.vary at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [Tangent.read,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
