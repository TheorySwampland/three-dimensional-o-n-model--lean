module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle

/-! Stabilize each finite panel and enlarged patch in a fixed sampled
frame. Only the finitely many squares used by this layout are needed,
before averaging over frames. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Filter MeasureTheory
open scoped Topology

variable {S : Finset Site → ℝ} {U : ℕ → Finset Site}
  {R : ℕ → Finset Site → Finset Site → ℝ} {C d₀ : ℝ} {ω : Circle × ℂ}

private theorem sample (h : Box S U R) {A B : Set ℂ} {P Q : ℕ → Finset Site}
    (hp : ∀ᶠ n in atTop, P n = sites ω A) (hq : ∀ᶠ n in atTop, Q n = sites ω B) :
    Tendsto (fun n => info (R n) ∅ (P n) (Q n)) atTop (𝓝 (sampleInfo S A B ω)) := by
  refine (h.tendsto_info (sites ω A) (sites ω B)).congr' ?_
  filter_upwards [hp, hq] with n h₁ h₂
  rw [h₁, h₂]

private theorem partition_frame (h : Box S U R) (hC : 0 ≤ C) (a : Bound U R ω C d₀)
    (p : Layout) (hd₀ : d₀ ≤ p.d) :
    sampleInfo S (band (-p.G) 0 (p.n * p.L)) (band p.w (p.w + p.G) (p.n * p.L)) ω ≤
      ∑ i ∈ Finset.range p.n, sampleInfo S (p.patch (-p.G) i) (p.patch p.w i) ω +
        p.allowance C := by
  have panels (t : ℝ) :
      ∀ᶠ n in atTop, p.panel (U n) (position ω) t = sites ω (band t (t + p.G) (p.seam p.n)) :=
    (h.grow.eventually_ge_atTop _).mono fun _ hn => p.panel_eq hn
  have patches (t : ℝ) (i : ℕ) :
      ∀ᶠ n in atTop, p.enlarged (U n) (position ω) t i = sites ω (p.patch t i) :=
    (h.grow.eventually_ge_atTop _).mono fun _ hn => p.enlarged_eq hn
  have hl := sample h (panels (-p.G)) (panels p.w)
  rw [neg_add_cancel] at hl
  have hr := tendsto_finsetSum (Finset.range p.n) fun i _ =>
    sample h (patches (-p.G) i) (patches p.w i)
  apply le_of_tendsto_of_tendsto hl (hr.add_const (p.allowance C))
  filter_upwards [h.finite, p.eventually_costs a.square hd₀] with n hn hu
  exact p.upper_of_costs hn hC hu

theorem partition (h : Box S U R) (ht : TranslationInvariant S) (hC : 0 ≤ C)
    (ha : ∀ᵐ ω ∂law, Bound U R ω C d₀) : StripPartition S C d₀ := by
  intro n L G w d hd hd₀ hdw hw hL
  let p : Layout := ⟨n, L, G, w, d, hd, hdw, hw, hL⟩
  exact p.average_upper h.empty ht (ha.mono fun _ a => partition_frame h hC a p hd₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box
