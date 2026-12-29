module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite sample predictions along the joint ultrafilter yield
strong exterior approximations on the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Extract

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (block data place sample)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

/-- At a finite sample, the exterior digits give a bounded predictor
of the specified reading with the stated squared loss. -/
abbrev FinitePrediction (r : Reading) (A : Finset Sweep.Site) (p : Index) (δ : ℝ) : Prop :=
  ∃ g : UniqueCFT.Entropy.Pattern (Patch.total p \ block p.2.2 A) → ℝ,
    (∀ x, |g x| ≤ 1) ∧
    (∑ x : UniqueCFT.Entropy.Pattern (Patch.total p),
      UniqueCFT.Entropy.weight (data (sample p.2.1)) x *
        (r.wave p x - g (rest (block p.2.2 A) x)) ^ 2) ≤ δ

private theorem cofinal_rows (hv : (V : Filter Index) ≤ mesh U) {P : Index → Prop}
    (h : ∀ᶠ p in V, P p) :
    ∀ᶠ i in U, ∃ᶠ n : ℕ in atTop, ∃ᶠ k : ℕ in atTop, P (i,n,k) := by
  by_contra hbad
  have hm : ∀ᶠ p in mesh U, ¬ P p := eventually_mesh.mpr
    ((Ultrafilter.eventually_not.mpr hbad).mono fun _ hi =>
      (not_frequently.mp hi).mono fun _ hn => not_frequently.mp hn)
  obtain ⟨p, hp, hnp⟩ := (h.and (hm.filter_mono hv)).exists
  exact hnp hp

private theorem eventually_predict (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (r : ℕ → Reading) (A : ℕ → Finset Sweep.Site)
    (hδ : ∀ δ > 0, ∀ᶠ p in V, FinitePrediction (r p.1) (A p.1) p δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, ∃ t : Reading, (∀ b ∈ t.s, b.1 ∉ A i) ∧
      ‖(r i).lattice ν - t.lattice ν‖ < ε := by
  let δ := (ε / 2) ^ 2
  have hδ₀ : 0 < δ := sq_pos_of_pos (half_pos hε)
  filter_upwards [cofinal_rows hv (hδ δ hδ₀)] with i hi
  have hrow : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ k₀ : ℕ, ∃ k ≥ k₀,
      FinitePrediction (r i) (A i) (i,n,k) δ := by
    intro n₀
    obtain ⟨n, hn, hk⟩ := frequently_atTop.mp hi n₀
    exact ⟨n, hn, frequently_atTop.mp hk⟩
  obtain ⟨t, hs, he⟩ := Outside.exists_reading hν i (A i) (r i) hδ₀ hrow
  refine ⟨t, hs, lt_of_pow_lt_pow_left₀ 2 hε.le (he.trans_lt ?_)⟩
  dsimp [δ]
  nlinarith only [sq_pos_of_pos hε]

/-- Choose one bounded exterior reading per row by approximating
the infimum of the admissible lattice errors. -/
theorem predict (hν : IsFreeBoundaryState betaChi ν) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Index) ≤ mesh U) (r : ℕ → Reading) (A : ℕ → Finset Sweep.Site)
    (hδ : ∀ δ > 0, ∀ᶠ p in V, FinitePrediction (r p.1) (A p.1) p δ) :
    ∃ t : ℕ → Reading, (∀ᶠ i in U, ∀ b ∈ (t i).s, b.1 ∉ A i) ∧
      Tendsto (fun i => ‖(r i).lattice ν - (t i).lattice ν‖) U (𝓝 0) := by
  let E (i : ℕ) := {e : ℝ | ∃ t : Reading, (∀ b ∈ t.s, b.1 ∉ A i) ∧
    e = ‖(r i).lattice ν - t.lattice ν‖}
  have hne (i : ℕ) : (E i).Nonempty := by
    let z : Reading := ⟨∅, fun _ => 0, by simp⟩
    exact ⟨_, z, fun _ hb => (Finset.notMem_empty _ hb).elim, rfl⟩
  have hb (i : ℕ) : BddBelow (E i) := by
    refine ⟨0, ?_⟩
    rintro e ⟨t, _, rfl⟩
    exact norm_nonneg _
  have hchoice (i : ℕ) : ∃ t : Reading, (∀ b ∈ t.s, b.1 ∉ A i) ∧
      ‖(r i).lattice ν - t.lattice ν‖ < sInf (E i) + 1 / ((i : ℝ) + 1) := by
    have hs : sInf (E i) < sInf (E i) + 1 / ((i : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := exists_lt_of_csInf_lt (hne i) hs
    exact ⟨t, ht, he⟩
  choose t ht he using hchoice
  refine ⟨t, .of_forall ht, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hrate : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  filter_upwards [eventually_predict hν hv r A hδ (half_pos hε),
    hrate.eventually_lt_const (half_pos hε)] with i hi hrate'
  obtain ⟨s, hs, hsmall⟩ := hi
  have hinf := csInf_le (hb i) (show ‖(r i).lattice ν - s.lattice ν‖ ∈ E i from ⟨s, hs, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith only [hinf, hsmall, hrate', he i]

/-- Pull the chosen exterior approximations onto the coupling and
identify their strong limit with the original limit. -/
theorem localization {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    (hν : IsFreeBoundaryState betaChi ν) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Index) ≤ mesh U) (h : Lp ℝ 2 ρ) (r : ℕ → Reading)
    (π : ℕ → Ξ → SpinConfiguration 2) (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (A : ℕ → Finset Sweep.Site) (X : ℕ → Set Site)
    (hX : ∀ i j, j ∉ A i → place j ∈ X i)
    (hr : Tendsto (fun i => ∫ ξ, ((r i).value (π i ξ) - h ξ) ^ 2 ∂ρ) U (𝓝 0))
    (hδ : ∀ δ > 0, ∀ᶠ p in V, FinitePrediction (r p.1) (A p.1) p δ) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ ((Cell.information (X i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 h) := by
  obtain ⟨t, hs, ht⟩ := predict hν hu hv r A hδ
  exact Pull.exists_approximation h r t U π hπ A X hX hs ht hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Extract
end
