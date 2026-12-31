module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Avoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the comparison grid uniformly for a finite set of supports and an arbitrary full-measure test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

theorem decreasing (ht : 0 < t) (h : n ≤ k) : step t k ≤ step t n :=
  div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem choose (hs : 0 < s) (hs' : s ≤ 1) (hR : 0 ≤ R)
    (hK : ∀ i ∈ K, 0 < i.2 ∧ i.2 ≤ R)
    (hc : (K.card:ℝ)*(R+2)*64*s^2 < 1/100)
    {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) :
    ∃ (t : ℝ) (n : ℕ), t ∈ Ioo (1:ℝ) 2 ∧ P t ∧
      18*step t n ≤ s ∧ s ≤ 19*step t n ∧
      ∀ j ≥ n, ∀ i ∈ K, ∀ k : ℕ, 0 < k → step t j ^4 ≤ |i.2-k*step t j| := by
  obtain ⟨n,u,hl,hu,he,h⟩ := initial hs hs'
  obtain ⟨t,ht,hp,hk⟩ := avoid hK hR hu hl
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_lt hc) hP
  obtain ⟨ha,hb⟩ := h t ht
  refine ⟨t,n,⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,hp,ha,hb,fun j hj i hi k hk' =>
    hk j hj i hi k hk' ((decreasing (by linarith only [ht.1,hl]) hj).trans_lt ?_)⟩
  linarith only [ha,hs']

def Clear (K : Finset (ℂ × ℝ)) (s : ℝ) : Prop :=
  (∀ i ∈ K, s^4 ≤ i.2) ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → s^4 ≤ dist i j

theorem spacing {A : Finset (ℂ × ℝ)} (hc : Clear A s) (ha : A ⊆ K)
    (ht : 0 < t) (hn : step t n ≤ s)
    (he : ∀ j ≥ n, ∀ i ∈ K, ∀ k : ℕ, 0 < k → step t j ^4 ≤ |i.2-k*step t j|)
    (hj : n ≤ k) : Spaced A (step t k) := by
  have h := pow_le_pow_left₀ (Dyadic.pos ht k).le ((decreasing ht hj).trans hn) 4
  exact ⟨fun i hi => h.trans (hc.1 i hi),fun i hi j hj => fun hd => h.trans (hc.2 i hi j hj hd),
    fun i hi => he k hj i (ha hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
