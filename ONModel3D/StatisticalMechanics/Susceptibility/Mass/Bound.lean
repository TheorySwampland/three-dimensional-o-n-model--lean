module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Finite
public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Model

/-! Reduction of the weak-field mass lower bound in disorder/slice.md
to the averaged finite differential estimate of disorder/average.md.
The constant is uniform up to a fixed upper bound on the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass

open PhaseDiagram.Threshold (Side Cube)
open Stiffness.Slab (fieldKernel)

/-- The averaged deficit bound on finite graphs. -/
def Estimate (N : ℕ+) (D : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (A : Frame N V E D) (f : V → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      A.delta f ≤ C * ∑ x, (A.m f x) ^ (16 / 5 : ℝ)

variable {N : ℕ+} {D β : ℝ} {i j k : Fin N}

theorem periodic_row (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β)
    {L : Side} (x : Cube L) :
    Probe.row (Torus.frame (Torus.homogeneous i j k hij hik hjk hβ) L) 1 x =
      periodic i j β L := by
  funext t
  have he : t • (1 : Cube L → ℝ) = fun _ => t := by ext; simp
  simp only [Probe.row, he, Pi.one_apply, one_mul, Torus.homogeneous_T, Torus.sum_translate,
    periodic]

theorem uniform_of_average (hA : Estimate N D) (hN : 3 ≤ N.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i j k : Fin N}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {β : ℝ}, β ∈ divergenceSet N → β ≤ D → ∀ h : ℝ, 0 < h → h ≤ 1 →
        1 ≤ C * h ^ 2 * (∑' x, fieldKernel β i j h x) ^ (11/3 : ℝ) := by
  obtain ⟨B, hB, ha⟩ := hA
  refine ⟨(11/5 * B) ^ (5/3 : ℝ), by positivity, ?_⟩
  intro i j k hij hik hjk β hd hβ h hh hh'
  refine limit_bound (by omega) hij hd hB hh fun L => ?_
  let G : Torus.Data N D := { Torus.homogeneous i j k hij hik hjk hd.1 with upper := hβ }
  have hr (x : Cube L) : Probe.row (Torus.frame G L) 1 x = periodic i j β L :=
    periodic_row hij hik hjk hd.1 x
  exact finite_bound 0 hr hB (ha _) hh hh'

theorem of_average (hA : Estimate N β) (hN : 3 ≤ N.val)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hd : β ∈ divergenceSet N) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      1 ≤ C * h ^ 2 * (∑' x, fieldKernel β i j h x) ^ (11/3 : ℝ) := by
  obtain ⟨C, hC, hu⟩ := uniform_of_average hA hN
  exact ⟨C, hC, hu hij hik hjk hd le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass
end
