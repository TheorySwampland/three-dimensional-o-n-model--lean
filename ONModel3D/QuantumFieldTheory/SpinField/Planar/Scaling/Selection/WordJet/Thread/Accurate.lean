module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative full-record change of base. Both the exceptional mass
and the pointwise precision are explicit in the local table errors,
the two separation costs and the common real history estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Path

open Finset PowerSeries
open Meet.Sparse
open scoped Classical

variable {H : History} {z : Path H} {k m d : ℕ} {a r τ μ E R ε η : ℝ}

/-- Absolute difference of the two translated full-record densities,
both expressed in the first law's units. -/
def discrepancy (z : Path H) (k m : ℕ) (a : ℝ) (x : H.law.Ω) : ℝ :=
  testNorm k a (C (H.law.p x / H.law.q x) * z.second x H.length -
    read m (z.first x H.length))

def Relative (z : Path H) (k m : ℕ) (a τ μ E : ℝ) : Prop :=
  ∃ g ⊆ H.good τ, (∑ x ∈ H.law.atoms \ g, (H.law.p x + H.law.q x) ≤ μ) ∧
    ∀ x ∈ g, 0 < H.law.p x ∧ 0 < H.law.q x ∧ z.discrepancy k m a x ≤ E

theorem accurate (h : H.Accurate τ μ E R) (hτ : 0 ≤ τ) (hu : τ ≤ 1/4)
    (hn : H.length * (2*τ) ≤ 1/4) (hE : E ≤ 1) (hR : R ≤ 1/2)
    (hd : 0 < d) (hr : 1 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/4)
    (hc : (∑ x ∈ H.law.atoms, z.control k m d a r x) + 3*z.variation k m a ≤ ε * η) :
    z.Relative k m a τ (μ + 4*η) (24*E + 30*ε + 48*H.length * (r⁻¹)^(m+1)) := by
  obtain ⟨g, hg, hm, he⟩ := h
  have hs := hg.trans (H.subset _)
  have hratio (x) (hx : x ∈ g) :
      H.law.p x ≤ 2*H.law.q x ∧ H.law.q x ≤ 2*H.law.p x := by
    obtain ⟨_, hq, _, h₀⟩ := he x hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h₀.trans hR)
    have hl : 1/2 ≤ H.law.p x / H.law.q x := by linarith only [h₁]
    have hr' : H.law.p x / H.law.q x ≤ 2 := by linarith only [h₂]
    exact ⟨(div_le_iff₀ hq).mp hr', by linarith only [(le_div_iff₀ hq).mp hl]⟩
  have hcost x hx := z.cost_nonneg k m d a r x (hs hx)
  obtain ⟨g', hg', hq', hp', hh⟩ := trim (fun x hx => H.law.right x (hs hx)) hcost
    (fun x hx => (hratio x hx).1.trans (le_add_of_nonneg_right (hcost x hx)))
    hε (hε'.trans (by norm_num)) ((z.cost_sum k m d a r hu hg).trans hc)
  refine ⟨g', hg'.trans hg, ?_, ?_⟩
  · have h₁ := add_le_add hp' hq'
    rw [← sum_add_distrib, sum_sdiff_eq_sub hg'] at h₁
    rw [sum_sdiff_eq_sub hs] at hm
    rw [sum_sdiff_eq_sub (hg'.trans hs)]
    linarith only [h₁, hm]
  intro x hx
  have hxg := hg' hx
  have hx₀ := hg hxg
  obtain ⟨hp, hq, hl, _⟩ := he x hxg
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ :=
    control_at hp hq (hratio x hxg).2 hd hε.le hε' (hh x hx).2
  have hreg : Chain.Regular (z.source x) (z.target x) (weights H x) H.length k m a r :=
    ⟨balanced H hx₀ hτ hu hn, initial H x, z.first_zero x (hs hxg), z.second_zero x (hs hxg),
      h₁, h₃, h₂.trans (by linarith only [hε']), h₄.trans (by linarith only [hε']),
      h₅.trans hε'⟩
  have hh' := hreg.complete hr (endpoint H hx₀ hn hp hq hE hl)
  refine ⟨hp, hq, hh'.trans ?_⟩
  unfold localError at h₅
  linarith only [h₂, h₄, h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Path
