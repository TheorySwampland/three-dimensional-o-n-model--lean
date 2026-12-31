module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Secant
import Mathlib.Tactic.Ring

/-! Use the central length difference on the whole chart to
represent the calibrated first variation. No division by the
limiting speed is needed. -/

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

def optical {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X) (φ : ℝ → ℝ)
    (p L D : Point 2 → ℝ) (y : Point 2) :=
  (compactPair A φ p (L+D) 0 y - compactPair A φ p (L-D) 0 y)/2

def slope (φ : ℝ → ℝ) (p D : Point 2 → ℝ) (y : Point 2) :=
  Reference.shiftValue φ 1 * D y * p y

variable (h : Route u F ν a r x l C φ) (A : Mixed.Table u ν (time F) (Reference.reading F a))

include h

theorem endpoints {k : ℕ → Site} {s t q : ℝ}
    (hs : Tendsto (fun i => ω i ((F i).position (k i))) u (𝓝 s))
    (ht : Tendsto (fun i => b i ((F i).position (k i))) u (𝓝 t))
    (hq : Tendsto (fun i => f i ((F i).position (k i))) u (𝓝 q)) :
    let c := Reference.shiftValue φ 1 * t * q
    Tendsto (fun i => offset (F i) (a i) (v i) (k i) (f i) (ω i) ((ω+b) i)) u (𝓝 c) ∧
      Tendsto (fun i => offset (F i) (a i) (v i) (k i) (f i) (ω i) ((ω-b) i)) u (𝓝 (-c)) := by
  have h₁ := (finite_change (b := v) h hs (hs.add ht)).mul hq
  have h₂ := (finite_change (b := v) h hs (hs.sub ht)).mul hq
  rw [add_sub_cancel_left] at h₁
  rw [show s-t-s = -t by ring,mul_neg,neg_mul] at h₂
  exact ⟨h₁,h₂⟩

theorem control (hs : Sites u F l v w z ω y L)
    (hf : Base u F z B f p) (hb : Trace u F z b y D)
    {c d e : ℕ → ℝ}
    (hc : Tendsto c u (𝓝 (slope φ p D 0)))
    (hd : Tendsto d u (𝓝 (slope φ p D y)))
    (he : Tendsto e u (𝓝 0)) :
    Tendsto (fun i => read (F i) (a i) (v i) (w i) (z i) (f i) (ω i)
      (c i) (d i) (e i)) u (𝓝 (optical A φ p L D y)) := by
  have ho : Tendsto (fun i => (F i).position ((0 : ℕ → Site) i)) u (𝓝 0) := by
    simp [Frame.position_zero]
  obtain ⟨h₁,h₂⟩ := endpoints (k := 0) (v := v) (ω := ω) (b := b) h
    (s := L 0) (t := D 0)
    (by simpa only [Pi.zero_apply,Frame.position_zero] using hs.origin)
    (by simpa only [Pi.zero_apply,Frame.position_zero] using hb.origin) (hf.start _ _ ho)
  obtain ⟨h₃,h₄⟩ := endpoints (v := w) h hs.other hb.other (hf.start _ _ hs.center)
  have h₅ := (h₁.sub h₂).div_const 2
  have h₆ := (h₃.sub h₄).div_const 2
  have h₇ := ((h₁.mul h₃).sub (h₂.mul h₄)).div_const 2
  have hx (s : ℝ) : (s - -s)/2 = s := by ring
  rw [hx] at h₅ h₆
  rw [neg_mul_neg,sub_self,zero_div] at h₇
  obtain ⟨_,_,hj⟩ := bounds h A hs hf
  refine transfer hj h₅ h₆ h₇ hc hd he ?_
  refine (((convergence h A (hb.add hs) hf).sub
    (convergence h A (hb.sub hs) hf)).div_const 2).congr' ?_
  filter_upwards [hj] with i hi
  exact (central_eq hi ((ω+b) i) ((ω-b) i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
