module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common pair of incidence points gives the two radial
deviation bounds, and a uniform delay across either changing wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric

structure Window (h : ℝ) (p q : ℂ) (ρ : ℝ) (b : ℂ) (X : Set ℂ) : Prop where
  inside : ∀ x ∈ X, 0 < power b ρ x + 2*h*reach p q x
  outside : ∀ x ∉ X, power b ρ x ≤ 2*h*reach p q x

variable {D : Set ℝ} {f : (ℝ → Prop) → Prop} {c : ℝ → ℂ}
    {b p q x : ℂ} {h s ρ : ℝ} {X Y : Set ℂ}

theorem near (p q x : ℂ) :
    (dist x p = reach p q x) ∨ (dist x q = reach p q x) := by
  rcases le_total (dist x p) (dist x q) with h|h
  · exact .inl (min_eq_left h).symm
  exact .inr (min_eq_right h).symm

theorem window (hf : Test D f) (hc : ∀ u ∈ D, dist (c u) b ≤ h)
    (hp : dist p b = ρ) (hq : dist q b = ρ)
    (hp' : Meets f c s p) (hq' : Meets f c s q)
    (he : ∀ x, x ∈ X ↔ f (fun u => 0 < power (c u) s x)) :
    Window h p q ρ b X := by
  constructor
  · intro x hx
    rw [he] at hx
    rcases near p q x with h|h
    · rw [← h]
      exact hp'.high hf hp hc hx
    rw [← h]
    exact hq'.high hf hq hc hx
  intro x hx
  rw [he] at hx
  rcases near p q x with h|h
  · rw [← h,← zero_add (2*_ * dist x p)]
    exact hp'.low hf hp hc hx
  rw [← h,← zero_add (2*_ * dist x q)]
  exact hq'.low hf hq hc hx

theorem reach_nonneg (p q x : ℂ) : 0 ≤ reach p q x := le_min dist_nonneg dist_nonneg

private theorem linear {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 1/20 ≤ ρ)
    (he : a^2 - ρ^2 ≤ 2*t) : a - ρ ≤ 40*t := by
  by_cases hx : a ≤ ρ
  · linarith only [hx,ht]
  linarith only [he,mul_nonneg (sub_nonneg.mpr (not_le.mp hx).le)
    (show 0 ≤ a+ρ-1/20 by linarith only [hr,ha])]

theorem Window.high (w : Window h p q ρ b X) (hr : 1/20 ≤ ρ) (hh : 0 ≤ h)
    (hx : x ∈ X) : dist x b - ρ ≤ 40*h*reach p q x := by
  have hs := w.inside x hx
  unfold power at hs
  rw [mul_assoc]
  exact linear dist_nonneg (mul_nonneg hh (reach_nonneg p q x)) hr (by linarith only [hs])

theorem Window.low (w : Window h p q ρ b X) (hr : 1/20 ≤ ρ) (hh : 0 ≤ h)
    (hx : x ∉ X) : ρ - dist x b ≤ 40*h*reach p q x := by
  have hs := w.outside x hx
  unfold power at hs
  rcases le_total ρ (dist x b) with ht|ht
  · exact (sub_nonpos.mpr ht).trans (mul_nonneg (by positivity) (reach_nonneg p q x))
  linarith only [hs,mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ ρ+dist x b-1/20 by linarith only [hr,show 0 ≤ dist x b from dist_nonneg])]

theorem Window.later (w : Window h p q ρ b X) (hf : Test D f)
    (hc : ∀ u ∈ D, dist (c u) b ≤ h) (hp : dist p b = ρ) (hq : dist q b = ρ)
    (hp' : Meets f c s p) (hq' : Meets f c s q)
    {c' : ℝ → ℂ} {s' : ℝ} (hx : x ∈ X)
    (hd : ∀ u ∈ D, power (c u) s x + 4*h*reach p q x ≤ power (c' u) s' x) :
    f (fun u => 0 < power (c' u) s' x) := by
  have ht := w.inside x hx
  have hl (t : ℂ) (he : dist x t = reach p q x) (hm : Meets f c s t)
      (ht' : dist t b = ρ) : f (fun u => 0 < power (c' u) s' x) := by
    refine hf ?_ hm.2
    intro u hu hv
    have ha := (abs_le.mp (power_compare ht' (hc u hu) s x)).1
    rw [he] at ha
    linarith only [ht,hv,ha,hd u hu]
  exact (near p q x).elim (fun he => hl p he hp' hp) (fun he => hl q he hq' hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
