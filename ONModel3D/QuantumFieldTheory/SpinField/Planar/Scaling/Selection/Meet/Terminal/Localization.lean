module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Absorption
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spatial increments of the posterior of a finite input. The
visit hypothesis concerns the original lattice and only positive
depths. The identity operator has exactly zero increments past the
input box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory NonGaussian
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem localization (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q),
      (∀ t j, 17 ≤ j → Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ) →
      ∃ (H : ℕ) (s C : ℝ), 0 < s ∧ s < 1 ∧ 0 ≤ C ∧ Localization hk H s C := by
  obtain ⟨δ,C,c,hδ,hC,he,hr⟩ := residual hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ r K q hc hk hv
  obtain ⟨B,_,hp⟩ := price hk
  obtain ⟨H,hH⟩ := pays B he
  refine ⟨H,Real.exp (-c/2),C,Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),
    hC.le,?_⟩
  apply of_residual (Real.exp_pos _) hC.le (fun _ _ => hH.before)
  intro t n d j hj hn' f g
  have hm := radius_le n (Tree.extent r t)
  have ht : Tree.radius n (Tree.extent r t)+16 ≤ j →
      Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ := by
    intro h
    have h₁ : 1 ≤ Tree.radius n (Tree.extent r t) := Nat.succ_pos _
    exact hv t j (by omega)
  rw [← mul_assoc C]
  exact (hr hc hk t n j d _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg f))
    (hp n d) (hm.trans hn') ht).trans (hH.absorb he hC.le hm hj (norm_nonneg f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
