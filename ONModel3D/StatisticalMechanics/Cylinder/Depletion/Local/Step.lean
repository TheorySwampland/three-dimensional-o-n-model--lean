module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Uniform
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Sublinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The segment length is chosen after the toll cutoff. This gives a
prescribed small cost per lattice spacing for that length, and a finite
uniform cost for single steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open MeasureTheory

variable {N : ℕ+} {β δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem choose_step (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hν : IsGibbsState β ν) (hp : ‖p‖ = 1) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ C : ℝ, 1 ≤ d ∧ 0 < C ∧ ∀ k : Fin 3,
      Controlled β ν p d k (δ*d) ∧ Controlled β ν p 1 k C := by
  set η := δ / 32 with hη
  have hη₀ : 0 < η := by positivity
  obtain ⟨T,hT,h⟩ := uniform hN hβ hν hp hη₀
  obtain ⟨d₀,hs⟩ := isSublinear hN hβ hm η hη₀
  obtain ⟨M,hM,hu⟩ := exists_mileage_le (N := N) hN hβ
  let d := max (max d₀ 1) ⌈T / η⌉₊
  have hd₀ : d₀ ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hd : 1 ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have ht : T ≤ (d:ℝ)*η :=
    (div_le_iff₀ hη₀).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hu₁ : η ≤ (d:ℝ)*η := le_mul_of_one_le_left hη₀.le (by exact_mod_cast hd)
  have hlong : η*d + η + 2*T + 8*(d+1)*η ≤ δ*d := by
    rw [show δ = 32 * η by linarith only [hη]]
    linarith only [hu₁,ht,hη₀]
  refine ⟨d, M*((1:ℕ)+1:ℝ) + η + 2*T + 8*((1:ℕ)+1:ℝ)*η, hd, by positivity, fun k => ⟨?_,?_⟩⟩
  · exact (h d k (η*d) fun π ht hg => (hs d hd₀ π ht hg p k hp).2).mono hlong
  · exact h 1 k _ fun π _ hg => hu π hg p hp k 1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
