module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A calibrated linear combination has a limit even when none
of its three covariances is known to converge separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov)
open Critical
open scoped Topology

variable {u : Ultrafilter ℕ} {M N D s t : ℝ} {a v w b c d : ℕ → ℝ}
    {F : ℕ → Frame} {z : ℕ → Site} {f ω : ℕ → Point 2 → ℝ}

theorem bounded_product {X : ℕ → ℝ} (h : ∀ᶠ i in u, |X i| ≤ M) (hb : Tendsto b u (𝓝 0)) :
    Tendsto (fun i => b i * X i) u (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have he := hb.abs.mul_const M
  rw [abs_zero,zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
  filter_upwards [h] with i hi
  rw [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

def read (G : Frame) (a v w : ℝ) (z : Site) (f ω : Point 2 → ℝ) (b c d : ℝ) :=
  -b * cov G f (G.point 0) (leg G a w z f ω)
    - c * cov G f (leg G a v 0 f ω) (G.point (G.position z))
    + d * cov G f (G.point 0) (G.point (G.position z))

theorem transfer {b' c' d' : ℕ → ℝ}
    (h : ∀ᶠ i in u, Joint (F i) (a i) (v i) (w i) (z i) (f i) (ω i) M N)
    (hb : Tendsto b u (𝓝 s)) (hc : Tendsto c u (𝓝 t)) (hd : Tendsto d u (𝓝 0))
    (hb' : Tendsto b' u (𝓝 s)) (hc' : Tendsto c' u (𝓝 t)) (hd' : Tendsto d' u (𝓝 0))
    (he : Tendsto (fun i => read (F i) (a i) (v i) (w i) (z i) (f i) (ω i)
      (b i) (c i) (d i)) u (𝓝 D)) :
    Tendsto (fun i => read (F i) (a i) (v i) (w i) (z i) (f i) (ω i)
      (b' i) (c' i) (d' i)) u (𝓝 D) := by
  have h₁ := bounded_product (h.mono fun _ hi => hi.first)
    (by simpa only [sub_self] using hb.sub hb' : Tendsto (fun i => b i-b' i) u (𝓝 0))
  have h₂ := bounded_product (h.mono fun _ hi => hi.second)
    (by simpa only [sub_self] using hc.sub hc' : Tendsto (fun i => c i-c' i) u (𝓝 0))
  have h₃ := bounded_product (h.mono fun _ hi => hi.both)
    (by simpa only [sub_self] using hd'.sub hd : Tendsto (fun i => d' i-d i) u (𝓝 0))
  have hh := ((he.add h₁).add h₂).add h₃
  rw [add_zero,add_zero,add_zero] at hh
  refine hh.congr fun i => ?_
  unfold read
  ring

def central (G : Frame) (a v : ℝ) (z : Site) (f ω η ξ : Point 2 → ℝ) :=
  (offset G a v z f ω η - offset G a v z f ω ξ)/2

def mixed (G : Frame) (a v w : ℝ) (z : Site) (f ω η ξ : Point 2 → ℝ) :=
  (offset G a v 0 f ω η * offset G a w z f ω η -
    offset G a v 0 f ω ξ * offset G a w z f ω ξ)/2

theorem central_eq {G : Frame} {A V W : ℝ} {p : Site} {g L : Point 2 → ℝ}
    (h : Joint G A V W p g L M N) (η ξ : Point 2 → ℝ) :
    read G A V W p g L (central G A V 0 g L η ξ) (central G A W p g L η ξ)
      (mixed G A V W p g L η ξ) = (G.pair V W p g η/A^2 - G.pair V W p g ξ/A^2)/2 := by
  rw [← sub_sub_sub_cancel_right _ _ (G.pair V W p g L/A^2),h.change,h.change]
  unfold read central mixed
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
