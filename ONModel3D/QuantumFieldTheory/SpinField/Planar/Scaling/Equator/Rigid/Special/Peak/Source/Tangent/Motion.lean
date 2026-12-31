module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Control
import Mathlib.Tactic.Ring

/-! The same central variation describes both the lattice
drift and a secant on the continuum chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Expansion (affine Sites Along)
open Critical
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f b ω : ℕ → Point 2 → ℝ} {y : Point 2} {p D L : Point 2 → ℝ}
variable (h : Route u F ν a r x l C φ) (A : Mixed.Table u ν (time F) (Reference.reading F a))

include h

variable {δ : ℕ → ℝ}

def swing (ω b : ℕ → Point 2 → ℝ) (δ : ℕ → ℝ) (i : ℕ) := ω i + δ i • b i

theorem slide {k : ℕ → Site} {s t q : ℝ}
    (hs : Tendsto (fun i => ω i ((F i).position (k i))) u (𝓝 s))
    (ht : Tendsto (fun i => b i ((F i).position (k i))) u (𝓝 t))
    (hq : Tendsto (fun i => f i ((F i).position (k i))) u (𝓝 q))
    (hδ : Tendsto δ u (𝓝 0)) (he : ∀ᶠ i in u, δ i ≠ 0) :
    let c i := offset (F i) (a i) (v i) (k i) (f i) (ω i) (swing ω b δ i)
    Tendsto (fun i => c i/δ i) u (𝓝 (Reference.shiftValue φ 1 * t * q)) ∧
      Tendsto c u (𝓝 0) := by
  intro c
  have hw := hs.add (hδ.mul ht)
  rw [zero_mul,add_zero] at hw
  have hd := moving_change (b := v) (δ := δ) (t := t) h hs hw (by
    refine ht.congr' ?_
    filter_upwards [he] with i hi
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hi])
  have hm : Tendsto (fun i => c i/δ i) u (𝓝 (Reference.shiftValue φ 1 * t * q)) := by
    refine (hd.mul hq).congr fun i => ?_
    rw [div_mul_eq_mul_div]
    rfl
  refine ⟨hm,?_⟩
  have hp := hm.mul hδ
  rw [mul_zero] at hp
  exact hp.congr' (he.mono fun _ hi => div_mul_cancel₀ _ hi)

theorem motion (hs : Sites u F l v w z ω y L) (hf : Base u F z B f p)
    (hb : Trace u F z b y D) (hδ : Tendsto δ u (𝓝 0)) (he : ∀ᶠ i in u, δ i ≠ 0) :
    Tendsto (fun i => ((F i).pair (v i) (w i) (z i) (f i) (swing ω b δ i)/a i^2 -
      (F i).pair (v i) (w i) (z i) (f i) (ω i)/a i^2)/δ i)
      u (𝓝 (optical A φ p L D y)) := by
  have ho : Tendsto (fun i => (F i).position ((0 : ℕ → Site) i)) u (𝓝 0) := by
    simp [Frame.position_zero]
  obtain ⟨h₁,_⟩ := slide (k := 0) (v := v) (ω := ω) (b := b) h
    (s := L 0) (t := D 0)
    (by simpa only [Pi.zero_apply,Frame.position_zero] using hs.origin)
    (by simpa only [Pi.zero_apply,Frame.position_zero] using hb.origin) (hf.start _ _ ho) hδ he
  obtain ⟨h₂,h₃⟩ := slide (v := w) h hs.other hb.other (hf.start _ _ hs.center) hδ he
  have h₄ := h₁.mul h₃
  rw [mul_zero] at h₄
  obtain ⟨_,_,hj⟩ := bounds h A hs hf
  refine (control h A hs hf hb h₁ h₂ h₄).congr' ?_
  filter_upwards [hj] with i hi
  rw [hi.change]
  simp only [read,Pi.zero_apply]
  ring

theorem derivative (hs : Sites u F l v w z ω y L) (hf : Base u F z B f p)
    (hb : Trace u F z b y D) :
    Tendsto (fun i => read (F i) (a i) (v i) (w i) (z i) (f i) (ω i)
      (Reference.speed (F i) (a i) (ω i 0)*f i 0*b i 0)
      (Reference.speed (F i) (a i) (ω i ((F i).position (z i)))*
        f i ((F i).position (z i))*b i ((F i).position (z i))) 0)
      u (𝓝 (optical A φ p L D y)) := by
  refine control h A hs hf hb ?_ ?_ tendsto_const_nhds
  · rw [slope,mul_right_comm]
    exact ((h.calibration.derivative _ _ hs.origin).mul
      (hf.start 0 0 tendsto_const_nhds)).mul hb.origin
  rw [slope,mul_right_comm]
  exact ((h.calibration.derivative _ _ hs.other).mul
    (hf.start _ _ hs.center)).mul hb.other

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
