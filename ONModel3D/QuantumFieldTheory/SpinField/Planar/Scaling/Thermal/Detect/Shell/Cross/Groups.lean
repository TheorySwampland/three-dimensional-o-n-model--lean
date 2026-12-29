module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Groups
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Resample

/-! Removal of the six separated groups of bonds in finite volume, along a
sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

open Stress.Fixed.Shell.Slide (Arm coord)

variable {n r : ℕ → ℕ} {X : ℕ → Observable} {L M : ℕ} {d ε : ℝ}

theorem trial_size (ht : Trial θ μ n r X) :
    ∀ᶠ j in atTop, r j < scale (n j) ∧ scale (n j) ≤ n j / 4 := by
  filter_upwards [small_div ht.large ht.small (by decide : 0 < 256)] with j hj
  exact ⟨hj, by unfold scale; omega⟩

theorem group_small (hν : ∀ j, Row (θ j) (μ j)) (hb : Current.BoundedTwist)
    (ht : Trial θ μ n r X) (hL : 256 ≤ L) (hM : 16 * L ≤ M)
    (g : ℕ → Arm → Observable) (hg : ∀ j i, Continuous (g j i))
    (hs : ∀ j i, DependsOn (g j i) (output (n j / 2) (n j / L) i : Set Site))
    (hbg : ∀ j i σ, |g j i σ| ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ m in atTop,
      |Delete.read (θ j) (Slide.origin m) (grouped m (n j) (n j / L) (n j / M))
        (fun σ => prepared (θ j) (n j) (X j) σ * ∏ i, g j i σ)| < ε := by
  classical
  let key (j : ℕ) := Frame (n j) (n j/L) ∧ 1 ≤ n j/M ∧ 16 * (n j/M) ≤ n j/L
  have hk : ∀ᶠ j in atTop, key j :=
    ht.large.eventually ((frame_eventually hL).and (thin_eventually hL hM))
  let A (j : ℕ) := patch (n j) (n j / M)
  let D (j : ℕ) := group (n j / 2) (n j / L) (n j / M)
  let G (j : ℕ) (i : Arm) := if key j then g j i else (0 : Observable)
  have hc (j i) : Continuous (G j i) := by
    unfold G
    split
    · exact hg _ _
    · exact continuous_const
  have hd (j i) : DependsOn (G j i) (A j i : Set Site) := by
    unfold G
    split
    · rename_i hj
      obtain ⟨hf, hv, hw⟩ := hj
      exact (hs j i).mono (Finset.coe_subset.mpr (output_patch hf.half hv (by omega)))
    · exact fun ⦃_ _⦄ _ => rfl
  have hu (j i σ) : |G j i σ| ≤ 1 := by
    unfold G
    split
    · exact hbg _ _ _
    · simp
  have hm : 100 ≤ M := by omega
  have ha : ∀ᶠ j in atTop, ∀ i,
      (∀ e ∈ D j i, e.1 ∈ A j i ∧ target e ∈ A j i) ∧
      ∀ x ∈ A j i, x ∈ box (n j) ∧ ((n j / 2 + n j / M : ℕ) : ℤ) < coord i x ∧
        ∀ k ≠ i.1, |x k| ≤ ((n j / 2 + 1 : ℕ) : ℤ) := by
    filter_upwards [hk] with j hj i
    exact ⟨fun _ hz => group_supported hj.1.half hz, fun _ hx => Finset.mem_filter.mp hx⟩
  have hv := Slide.eventually_groups hν (Slide.mixed_of_twist hb) ht
    (fun j => scale (n j)) (trial_size ht) M hm D A G ha hc hd hu ε he
  filter_upwards [hv, hk] with j hj hkey
  simpa only [G, ite_eq_left hkey] using! hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
