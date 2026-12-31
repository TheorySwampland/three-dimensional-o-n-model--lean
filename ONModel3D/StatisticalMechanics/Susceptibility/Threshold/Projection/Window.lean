module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Result

/-! Compactness inputs for the genuine lattice windows. Both the full
peak and every selected inner level use the same original support.
The ultrafilter may follow a further subsequence of the lattice rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField Critical Planar.Scaling
open NonGaussian (betaChi)
open Orbit (window)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s n k i u : ℕ → ℕ}
    {p : Ultrafilter ℕ} {c C ρ : ℝ} {A : ℕ → ℝ}

theorem window_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hpos : ∀ j, 0 < s j) (hs : Tendsto s (p : Filter ℕ) atTop)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 95/32) (hn : Tendsto n (p : Filter ℕ) atTop)
    (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ᶠ j in p, Orbit.History (dyadic ν s (fun j => window ν hS f (hpos j)) j)
      0 (n j) ((2:ℝ)^ρ) c C)
    (hu : ∀ᶠ j in p, u j = mesh s n j) :
    Compact.Input ν p u s (fun j => window ν hS f (hpos j)) ρ ((2:ℝ)^ρ * C) := by
  obtain ⟨M,hM,ht⟩ := Window.start hν hS hf 128 (by decide)
  apply bounded_input hν hρ hr hc hC hM hs hn hu hh
  · filter_upwards [hs.eventually_ge_atTop 3] with j hj
    exact Orbit.window_local ν hS f (hpos j) hj
  filter_upwards [hs.eventually ht] with j hj
  exact hj (hpos j)

theorem window_peak_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hpos : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 95/32)
    (h : Orbit.Peak (dyadic ν s (fun j => window ν hS f (hpos j))) ((2:ℝ)^ρ) n)
    (hi : Tendsto i (p : Filter ℕ) atTop) :
    Compact.Input ν p (mesh s n ∘ i) (s ∘ i) ((fun j => window ν hS f (hpos j)) ∘ i)
      ρ ((2:ℝ)^ρ) := by
  have hw := window_input hν hS hf (p := p) (s := s ∘ i) (n := n ∘ i)
    (fun j => hpos (i j)) (hs.comp hi)
    hρ hr (h.scale.comp hi) one_pos one_pos (hi.eventually (peak_record h))
    (u := mesh s n ∘ i) (.of_forall fun _ => rfl)
  simpa only [Function.comp_def,mul_one] using hw

theorem window_inner_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hpos : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 95/32) (hn : Tendsto n atTop atTop)
    (h : Orbit.Inside (dyadic ν s (fun j => window ν hS f (hpos j))) n ((2:ℝ)^ρ) k A)
    (j : ℕ) (hi : Tendsto i (p : Filter ℕ) atTop) :
    Compact.Input ν p (mesh s (fun l => n l - k j) ∘ i) (s ∘ i)
      ((fun l => window ν hS f (hpos l)) ∘ i) ρ ((2:ℝ)^ρ * 2) := by
  have hl : Tendsto (fun l => n l - k j) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hn.eventually_ge_atTop (a+k j)] with l hle
    omega
  have hw := window_input hν hS hf (p := p) (s := s ∘ i) (n := (fun l => n l-k j) ∘ i)
    (u := mesh s (fun l => n l-k j) ∘ i) (fun l => hpos (i l)) (hs.comp hi)
    hρ hr (hl.comp hi) one_pos zero_lt_two (hi.eventually (inner_record h j))
    (.of_forall fun _ => rfl)
  simpa only [Function.comp_def] using hw

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
