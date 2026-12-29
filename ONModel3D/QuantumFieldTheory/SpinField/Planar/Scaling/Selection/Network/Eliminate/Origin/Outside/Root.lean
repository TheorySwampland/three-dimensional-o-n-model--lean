module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Root.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Root.Partition

/-! One nonnegative digit table approximates the plane vector in the
actual finite samples and the square-root mass in every finer partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Filter
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Config Row hit)
open NonGaussian (betaChi)
open scoped Classical

attribute [local irreducible] Light.Plane.restrict Light.Wave.state

set_option maxHeartbeats 600000 in
theorem root {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (u : Light.Plane.Whole ν)
    (hu : ∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ u.val σ = (t : ℂ))
    {A : Config → ℝ} (hA : ∀ D : Set Config, MeasurableSet[Recovery.Plane.face] D →
      (∫ σ in D, ‖u.val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset Bit) (f : Row s → ℝ), (∀ w, 0 ≤ f w) ∧
      (∀ i : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∃ hs : s ⊆ Light.Patch.total (i,n,k),
        ‖Light.Plane.restrict ν (i,n,k) u - WithLp.toLp 2
          (fun z => (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val (i,n,k) z)‖ ≤ ε) ∧
      (∀ (t : Finset Bit) (hst : s ⊆ t), (∑ w : Row t, (√(∫ σ in hit w, A σ ∂ν.toMeasure) -
        f (Light.Wave.restrictBits hst w) * √(ν.toMeasure.real (hit w)))^2) ≤ ε^2) := by
  obtain ⟨s,f,hf,he⟩ := rootTable_dense ν u hu (half_pos hε)
  refine ⟨s,f,hf,?_,?_⟩
  · intro i
    refine (rootTable_eventually hν f i (half_pos hε)).mono fun n hn => hn.mono ?_
    intro k hk
    obtain ⟨hs,hk⟩ := hk
    refine ⟨hs,?_⟩
    let R := Light.Plane.restrict ν (i,n,k)
    let v : Light.Wave.Layer (i,n,k) := WithLp.toLp 2
      (fun z => (f (Light.Wave.restrictBits hs z) : ℂ) * Light.Wave.state.val (i,n,k) z)
    change ‖R u - v‖ ≤ ε
    have hv : ‖R (rootTable ν f) - v‖ ≤ ε/2 := hk
    have hdist : ‖R u - R (rootTable ν f)‖ ≤ ε/2 := by
      rw [← map_sub]
      refine ((R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (Light.Plane.restrict_bound ν (i,n,k)))).trans ?_
      rw [norm_sub_rev]
      exact he.le
    calc
      _ ≤ ‖R u - R (rootTable ν f)‖ + ‖R (rootTable ν f) - v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε/2 + ε/2 := add_le_add hdist hv
      _ = ε := add_halves ε
  · intro t hst
    refine (rootTable_partition u hA f hf hst).trans ?_
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) ((he.trans (half_lt_self hε)).le) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
