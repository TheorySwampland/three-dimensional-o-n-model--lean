module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sorted
import Mathlib.Tactic.Linarith

/-! Combining the true-set avoidance estimates and the magnetic plan
bounds. The same calibration controls the finite-volume comparisons
at the shell scale and at every descendant scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Filter
open scoped ENNReal


variable {ν : Channel.State} {d : Rate} {l n B q : ℕ} {M δ m K C E γ α : ℝ}
    {g : Problem n M δ m B}

namespace Problem

/-- Only single-step plans are needed. A plan may depend on the
old labels but precedes the choice of the panels on the child gaps. -/
def probes (g : Problem n M δ m B) (ν : Channel.State) (d : Rate)
    (q : ℕ) (K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ u ∈ cube (Fin n), ∀ (G : Gap g.y g.R ∅) (j : ℕ),
    let N := ratio g.R j
    G.Q ⊆ g.W → Ready d g.R G.width N → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (t : Auxiliary.Plan g.μ (boxSum ν B) g.W (g.seen k u) G d N Ω),
        (∀ ω, ∃ S : Finset (Site × Site), g.J ∪ t.A ω = S.biUnion Layer.rect ∧
          (S.card : ℝ) ≤ N^q) ∧
        Bridge.Mean ν t.ρ G.left.band G.right.band (fun ω => g.J ∪ t.A ω) g.Λ g.R
          (K / N^(Bridge.exponent (d.p+1) (q+1))) ∧

        (∀ i, Measurable (fun ω => (t.Y ω).weight i)) ∧
        (∀ i, MeasurableSet {ω | i ∈ (t.Y ω).support}) ∧
        (∀ i, MeasurableSet {ω | i ∈ t.A ω})

theorem setup (a : Bridge.Calibration ν E C γ) (d : Rate) (l q : ℕ) (hk : 0 ≤ K)
    (hc : 72 * |betaChi| ≤ d.C) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ {n : ℕ} {M δ : ℝ} (g : Problem n M δ m B),
      Range d l M δ m → g.probes ν d q K →
        g.Setup ν d ((M*m^3)^d.p) (m^l) := by
  obtain ⟨z, hz⟩ := eventually_atTop.1 (Bridge.compares_measurable a d q hk)
  filter_upwards [eventually_ge_atTop z] with m hm
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*m^l)^(4*d.p)))]
    with B hb hs
  intro n M δ g h hp
  refine ⟨a.free, hb, h.positive, hc, h.threshold.trans h.unit_bound, h.upper,
    h.sides.trans h.unit_bound, hs, ?_⟩
  intro k u hu G j hq he ht hr
  obtain ⟨Ω, inst, t, ho, ha, hw, hy, hn'⟩ := hp k u hu G j hq he ht hr
  let N := ratio g.R j
  have hN : m ≤ N := h.base.trans (h.lower.trans ht)

  have ht' := g.limited (k := k) hu (zero_le_one.trans h.fixed) (zero_le_one.trans h.one)
  have hh := h.one.trans hN
  have hn := h.normal.trans hN
  have hs₁ := g.normalize a.free hb (h.local_cap ht) hh hn
  have hs₂ := g.normalize a.free hb (N := N) (p := d.p) le_rfl hh hn
  have hcmp := hz N (hm.trans hN) G he g.σ (g.seen k u)
    (NonGaussian.Threshold.boxSum_pos a.free B) (g.seen_local _ _) g.core g.contains
    g.room ht' hs₁ hs₂ t
  rw [g.seen_truth] at hcmp
  exact ⟨Ω, inst, t, fun L R hL hR h₁ h₂ =>
    hcmp ho ha L R hL hR h₁ h₂ hw hy hn'⟩

end Problem

/-- Uniform local data use two finite powers for box counts and
the corresponding powers for avoidance. No recursive information
bound or terminal panel is required of the data. -/
def Designs (ν : Channel.State) (d : Rate) (l : ℕ) (α : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, ∀ hδ : 0 < δ,
    ∃ (q j : ℕ) (K C : ℝ), 0 ≤ K ∧ 2048 * d.C ^ 2 ≤ C ∧
      ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop, ∀ g : Problem n M δ m B,
        g.probes ν d q K ∧
        ∀ i : Fin n, ∀ u ∈ cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
          Nonempty (Mark g hδ ν i u (l*d.p+1) j K C α Ω)


theorem Designs.input (a : Bridge.Calibration ν E C γ)
    (h : Designs ν d l α) (hc : 72 * |betaChi| ≤ d.C) (hl : Power d l) (ha : 0 < α) :
    Input ν := by
  refine ⟨l, α, ha, ?_⟩
  intro n hn M hM δ hδ
  obtain ⟨q,j,K,F,hk,hf,hp⟩ := h n hn M hM δ hδ
  have hb : 0 < F := by nlinarith [d.constant]
  refine ⟨F, hb, ?_⟩
  filter_upwards [range_eventually hl hM hδ, hp, Problem.setup a d l q hk hc,
    bounds a d l j hk] with m hm hs hu hv
  filter_upwards [hs, hu, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*m))] with B hg ht hr
  intro g
  obtain ⟨hw, hw'⟩ := hg g
  exact hv g hm hn hr hf (ht g hm hw) hw'

theorem Designs.average (a : Bridge.Calibration ν E C γ)
    (h : Designs ν d l α) (hc : 72 * |betaChi| ≤ d.C) (hl : Power d l) (ha : 0 < α) :
    Average ν :=
  Shell.average (h.input a hc hl ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
