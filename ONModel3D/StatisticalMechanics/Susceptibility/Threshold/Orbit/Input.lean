module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Window

/-! The outer record supplies a compactness input on the original
lattice. Its support radius and the terminal mesh may both move.
Only the number of intervening dyadic levels has to diverge. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter QuantumFieldTheory.SpinField Critical NonGaussian Planar.Scaling
open Thermal.Bond (State)
open Projection (rebase mesh)

variable {ν : State} {S : LatticeFamily} {f : RealTest}
    {N i k t J : ℕ → ℕ} {p : Ultrafilter ℕ} {c C W ρ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ j, 0 < N j) (hLate : Tendsto N atTop atTop)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 95/32)

include hν hS hf hLate hρ hr

theorem bounded_input (hc : 0 < c) (hC : 0 < C) (hW : 0 ≤ W)
    (hw : ∀ j l, profile ν hS f hN j l l ≤ W)
    (hi : Tendsto i (p : Filter ℕ) atTop)
    (hk : Tendsto (fun r => k r - t r) (p : Filter ℕ) atTop)
    (hh : ∀ᶠ r in p, History (profile ν hS f hN (i r) (t r)) (t r+1) (k r)
      ((2:ℝ)^ρ) c C) :
    Compact.Input ν p (mesh (N ∘ i) k) (rebase (N ∘ i) t)
      (fun r => reading ν hS f hN (i r) (t r)) ρ ((2:ℝ)^ρ * max C (W/c)) := by
  have hs := Projection.rebase_late (hLate.comp hi) t
  have hp (r : ℕ) : 0 < rebase (N ∘ i) t r := Nat.mul_pos (by positivity) (hN (i r))
  have ht : ∀ᶠ r in p, t r ≤ k r := by
    filter_upwards [hk.eventually_ge_atTop 1] with r hr'
    omega
  refine Projection.window_input hν hS hf hp hs hρ hr hk hc
    (hC.trans_le (le_max_left _ _)) ?_ ?_
  · filter_upwards [hh,ht] with r hhr htr
    have he := hhr.extend (Real.one_le_rpow one_le_two hρ) hc hW (hw _ _)
    exact Projection.rebase_record (s := N ∘ i)
      (X := fun r => reading ν hS f hN (i r) (t r)) htr he
  exact ht.mono fun r htr => (Projection.rebase_mesh (N ∘ i) htr).symm

theorem window_input (hc : 0 < c) (hC : 0 < C)
    (hi : Tendsto i (p : Filter ℕ) atTop)
    (hk : Tendsto (fun r => k r - t r) (p : Filter ℕ) atTop)
    (hh : ∀ᶠ r in p, History (profile ν hS f hN (i r) (t r)) (t r+1) (k r)
      ((2:ℝ)^ρ) c C) :
    ∃ M > (0:ℝ), Compact.Input ν p (mesh (N ∘ i) k) (rebase (N ∘ i) t)
      (fun r => reading ν hS f hN (i r) (t r)) ρ M := by
  obtain ⟨W,hW,hw⟩ := profile_cap hν hS hf hN
  exact ⟨_,mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (hC.trans_le (le_max_left _ _)),
    bounded_input hν hS hf hN hLate hρ hr hc hC hW.le (fun j l => hw j l l) hi hk hh⟩

theorem reference_input {l : ℕ} (hJ : Tendsto J atTop atTop)
    (href : Reference (fun j => profile ν hS f hN j l) J (l+1) ((2:ℝ)^ρ) c C)
    (hi : Tendsto i (p : Filter ℕ) atTop) :
    ∃ M > (0:ℝ), Compact.Input ν p (mesh (N ∘ i) (J ∘ i))
      (rebase (N ∘ i) (fun _ => l)) (fun r => reading ν hS f hN (i r) l) ρ M := by
  have ht := hJ.comp hi
  refine window_input hν hS hf hN hLate hρ hr href.pos href.cost
    (t := fun _ => l) hi ?_ ?_
  · refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [ht.eventually_ge_atTop (l+m)] with r hr'
    omega
  filter_upwards [hi.eventually href.controlled,ht.eventually_ge_atTop (l+1)] with r h hr'
  exact h _ hr' le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
