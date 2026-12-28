module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral

/-! Separate the loss on the true hard cut from the comparison at
the rounded shoulder. Both are nonnegative and measured on the original
lattice. Their sum supplies the shortfall in the radial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)
open Potential.Radial (gap_integrable)

variable {S : Finset Sweep.Site → ℝ} {g : ℝ → ℝ → ℝ} {b : ℕ → ℝ} {M B a v : ℝ}

def length (a : ℝ) := a ^ (1/16:ℝ)

def reserve (S : Finset Sweep.Site → ℝ) (g : ℝ → ℝ → ℝ) (a t : ℝ) :=
  max (slope S (a/2) t - Tube.reading S t - g a t) 0 + loss S (a/2) (length a) t

theorem length_pos (ha : 0 < a) : 0 < length a := rpow_pos_of_pos ha _

theorem reserve_nonneg (hs : StripEntropy S M) (g : ℝ → ℝ → ℝ) (ha : 0 < a) (t : ℝ) :
    0 ≤ reserve S g a t :=
  add_nonneg (le_max_right ..) (loss_nonneg hs (half_pos ha).le (length_pos ha).le t)

theorem reserve_integrable (hs : StripEntropy S M) (ha : 0 < a) {t : ℝ} {k : ℕ}
    (hg : IntegrableOn (fun s => g a (t+s)) (Potential.band k)) :
    IntegrableOn (fun s => reserve S g a (t+s)) (Potential.band k) :=
  (gap_integrable ((slope_integrable hs (half_pos ha).le t k).sub (reading_integrable hs t k))
    hg).add (loss_integrable hs (half_pos ha).le (length_pos ha) t k)

theorem shortfall_le (hs : StripEntropy S M) (ha : 0 < a) {t : ℝ} {k : ℕ}
    (hg : IntegrableOn (fun s => g a (t+s)) (Potential.band k)) :
    shortfall k (armDifference (arm S) (Tube.reading S) (length a) t)
      (fun s => g a (t+s)) ≤ ∫ s in Potential.band k, reserve S g a (t+s) := by
  have hi := (arm_integrable hs (length_pos ha) t k).sub (reading_integrable hs t k)
  refine setIntegral_mono_on (gap_integrable hi hg) (reserve_integrable hs ha hg)
    measurableSet_Icc ?_
  intro s _
  apply max_le _ (reserve_nonneg hs g ha (t+s))
  change arm S (length a) (t+s) - Tube.reading S (t+s) - g a (t+s) ≤ _
  unfold reserve
  linarith only [secant_le hs (half_pos ha).le (length_pos ha) (t+s),
    le_max_left (slope S (a/2) (t+s) - Tube.reading S (t+s) - g a (t+s)) 0]

def Expense (S : Finset Sweep.Site → ℝ) (g : ℝ → ℝ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (D : ℝ) (u : ℕ → ℝ → ℝ),
    (∀ j t, 0 ≤ u j t) ∧
    (∀ m : ℕ, ∀ t, ∑ j ∈ Finset.range m, u j t ≤ D * (1 + log ((m:ℝ)+1))) ∧
    ∀ᶠ j in atTop, ∀ t,
      (∫ s in Potential.band k, reserve S g (b j) (t+s)) ≤
        D * b j ^ (1/32:ℝ) + 4 * u j t

theorem Expense.estimate (h : Expense S g b) (hs : StripEntropy S M)
    (hb : Potential.Aperture b B) (ho : ∀ s, AntitoneOn (fun u => g u s) (Ioc 0 B))
    (hg : ∀ u ∈ Ioc 0 B, ∀ t k, IntegrableOn (fun s => g u (t+s)) (Potential.band k))
    (hp : ∀ k, ∃ D : ℝ, ∀ᶠ l : ℕ in atTop, ∀ t v : ℝ,
      0 < v → v ≤ (π/l)^8 →
      Potential.Radial.signed k (fun s => g (π/l) (t+s))
        (armDifference (arm S) (Tube.reading S) v t) ≤ D * √(π/l)) :
    Potential.Radial.Estimate (arm S) (Tube.reading S) g b B := by
  refine ⟨hb,ho,integrable hs,hg,?_,hp⟩
  intro k
  obtain ⟨D,u,hu,hm,he⟩ := h k
  refine ⟨D,u,hu,hm,?_⟩
  filter_upwards [he] with j hj t
  exact (shortfall_le hs (hb.valid j).1 (hg _ (hb.valid j) t k)).trans (hj t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
