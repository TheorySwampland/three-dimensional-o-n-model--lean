module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Sorted
import Mathlib.Tactic.Linarith

/-! Two auxiliary panels remain comparable after the exact record
and the sampled trial. Both panel prices are in the same units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label Rate Ready Gap sites truth)
open Equator.Window.Ramp.White (Tag labels)
open Equator.Window.Ramp.Shell
open Equator.Prior.Sheet (Thin)
open Detect (Row Coupling coupling_pos)
open UniqueCFT.Entropy (cmi)

variable {C D ν K : ℝ}

theorem compares (a : Detect.Window.Bridge.Calibrated D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β μ → ∀ {c : Site} {r : ℕ} {U Λ : Finset Site} (g : Gap c r ∅),
      (r:ℝ) * Thermal.m β ≤ 1 → Ready d r g.width N → ∀ (σ : SpinConfiguration 2) {X T : ℝ} (B : Finset Label),
      0 < X → sites B ⊆ U → move c (box (2*r)) ⊆ U → U ⊆ Λ → move c (box (4*r)) ⊆ Λ →
      Limited B.toRight T →
      (T + N^d.p)/X ≤ N^(96*(d.p+1)) / boxSum μ r →
      N^(96*d.p)/X ≤ N^(96*(d.p+1)) / boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (t : Auxiliary.Plan (volumeLaw β Λ 0 σ) X U B g d N Ω),
      (∀ x, Thin (B.toLeft ∪ t.A x) (N^q)) →
      Detect.Window.Bridge.Mean β μ t.ρ g.left.band g.right.band (fun x => B.toLeft ∪ t.A x) Λ r
        (K / N^(Equator.Window.Bridge.exponent (d.p+1) (q+1))) →
      ∀ (L R : Panel), L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) → Disjoint B L.read → Disjoint B R.read →
      (∀ i, Measurable (fun x => (t.Y x).weight i)) →
      (∀ i, MeasurableSet {x | i ∈ (t.Y x).support}) →
      (∀ i, MeasurableSet {x | i ∈ t.A x}) → t.Compares L R := by
  filter_upwards [finite_decay a (d.p+1) q 1 hk,eventually_ge_atTop (8:ℝ)] with N h hn
  intro β μ _ hμ c r U Λ g hmass hg σ X T B hx hB hu hu' hv hT hX hM Ω inst t ho hm L R hl hr h₁ h₂ hw₀ hy₀ ha₀
  have hi := Detect.Window.Bridge.auxiliary_integrable σ hB hu hu' t hl.1 hr.1 h₁ h₂ hw₀ hy₀ ha₀
  obtain ⟨_,hr',hw,_,hb⟩ := ready d g hn hg
  have hN : 0 ≤ N := by linarith only [hn]
  let Z := max (T + N^d.p) (N^(96*d.p))
  have hp : Z / X ≤ N^(96*(d.p+1)) / boxSum μ r := by
    rcases max_choice (T + N^d.p) (N^(96*d.p)) with he|he
    · exact (congrArg (· / X) he).trans_le hX
    exact (congrArg (· / X) he).trans_le hM
  have ht : t.W ⊆ U := t.inner.trans (g.middle_band.trans ((band_cover g).trans hu))
  have he (x) := auxiliary_cross (volumeLaw β Λ 0 σ) X hB
    (hl.1.trans ((band_cover g.left).trans hu))
    (hr.1.trans ((band_cover g.right).trans hu))
    ((t.support x).1.trans ht) ((t.plan x).trans ht)
  refine ⟨hi,le_trans ?_ hb⟩
  simp_rw [he] at hi ⊢
  have hy (x) : (t.Y x).support ⊆ g.middle := (t.support x).1.trans t.inner
  have hf (x) := bottom_fresh g hl.1 hr.1 (hy x) h₁ h₂
  have hs (x) := bottom_sites hB ((t.support x).1.trans ht) ((t.plan x).trans ht)
  have hz : N^(96*d.p) ≤ Z := le_max_right ..
  have hv' (x) : Limited (B.toRight ∪ tags (t.Y x)) Z :=
    (hT.union (tags_limited (pow_nonneg hN _) (t.support x))).raise (le_max_left ..)
  have hc := h β μ hμ g hmass hw hr' σ hx hp t.ρ L R
    (fun x => B.toRight ∪ tags (t.Y x)) (fun x => B.toLeft ∪ t.A x)
    ⟨hl.1,fun j hj => ⟨(hl.2 j hj).1,(hl.2 j hj).2.trans hz⟩⟩
    ⟨hr.1,fun j hj => ⟨(hr.2 j hj).1,(hr.2 j hj).2.trans hz⟩⟩
    hv' (fun x => (hf x).1) (fun x => (hf x).2)
    (fun x => (hs x).1.trans hu') (fun x j hj => hu' ((hs x).2 j hj))
    hv ho hm hi
  simpa only [pow_one] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
