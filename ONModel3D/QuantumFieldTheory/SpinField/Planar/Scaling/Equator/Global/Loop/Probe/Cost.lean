module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean

/-! The original short central pressure and the original pair of
endpoint pressures bound the two truncation errors after taking
the physical product average with the same smooth time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {ρ : ProbabilityMeasure ℝ} {S : Finset Sweep.Site → ℝ} {M a : ℝ} {i j : ℕ}

theorem test_order (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T : ℝ) (n : ℕ) (s : ℝ) (hij : i ≤ j) :
    test ρ T n s (fun R r => cap S R r i) ≤ test ρ T n s (fun R r => cap S R r j) :=
  mean_mono (cap_observed S (observed_inner hρ T s) (observed_scale ..) _)
    (cap_observed S (observed_inner hρ T s) (observed_scale ..) _)
    ((gap hρ T s).mono fun _ hz => cap_mono hs hz hij) n

theorem test_identity (S : Finset Sweep.Site → ℝ)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T : ℝ) (n : ℕ) (s : ℝ) (j : ℕ) :
    test ρ T n s (impulse S) - test ρ T n s (fun R r => cap S R r j) =
      test ρ T n s (fun R r => Lattice.value S R r (j+5)) := by
  have hR := observed_inner hρ T s
  have hr := observed_scale ρ T s
  rw [test,test,test,← mean_sub (impulse_observed S hR hr) (cap_observed S hR hr j)]
  simp only [net]

theorem test_compare (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T : ℝ) (n : ℕ) (s : ℝ)
    (ha : a ∈ Icc 0 (π/2)) (j : ℕ) :
    test ρ T n s (fun R r => central S R r a) ≤ test ρ T n s (fun R r => cap S R r j) +
      test ρ T n s (fun R r => omitted S R r a j) ∧
    test ρ T n s (fun R r => cap S R r j) ≤ test ρ T n s (fun R r => central S R r a) +
      test ρ T n s (fun R r => edges S R r a j) := by
  have hR := observed_inner hρ T s
  have hr := observed_scale ρ T s
  have hc := central_observed hs hR hr ha.2
  have hb := cap_observed S hR hr j
  have ho := omitted_observed hs hR hr ha.2 j
  have he := edges_observed hs hR hr ha.2 j
  unfold test
  rw [← mean_add hb ho,← mean_add hc he]
  exact ⟨mean_mono hc (hb.add ho) ((gap hρ T s).mono fun _ hz => (compare hz hs ha j).1) _,
    mean_mono hb (hc.add he) ((gap hρ T s).mono fun _ hz => (compare hz hs ha j).2) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
