module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Low
public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Polarization
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Plane
import Mathlib.Tactic

/-! The trivial type has zero Casimir shift in every momentum and energy window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ u v ε : ℝ} {lead : ℕ+ → ℝ} {p : Option Momentum}

theorem casimir (N : ℕ+) : HasCasimir (action N) 0 := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro i j h
    exact ⟨Casimir.rot h.ne, Casimir.rot_val h.ne, fun x => hasDerivAt_const 0 x⟩
  · intro x
    simp

theorem admissible_none (L : ℕ+) : Admissible L none := fun _ h => nomatch h

theorem admissible_zero (L : ℕ+) : Admissible L (some 0) := by
  intro k hk i
  have h : k = 0 := (Option.some.inj hk).symm
  simp [h]

/-- Specializing the uniform window count to degree zero gives exact
singlet dimensions without moving either endpoint. -/
theorem window {n : ℕ} (hp : ∀ L, Admissible L p)
    (hc : Uniformly N 1 (fun L _ R c p => WindowCount β ρ (lead L) c L R p u v))
    (hs : HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧
      frequency a ∈ Set.Ioo u v} => multiplicity (action N) a.val) n) :
    ∀ᶠ L : ℕ+ in atTop, Even L.val →
      let W := singlets β (lead L) N L p {E : ℝ | L.val * E ∈ Set.Ioo u v}
      Module.Finite ℂ W ∧ Module.finrank ℂ W = n := by
  unfold Uniformly at hc
  filter_upwards [hc] with L h hL
  exact count (h hL 1 (action N) (isType N)
    (degree N (mul_nonneg zero_le_one (Real.sqrt_nonneg _))) 0 (casimir N) p (hp L)) hs

theorem central_interval (L : ℕ+) (ε : ℝ) :
    {E : ℝ | |L.val * E - 4 * Real.pi| < ε} =
      {E : ℝ | L.val * E ∈ Set.Ioo (4 * Real.pi - ε) (4 * Real.pi + ε)} := by
  ext E
  simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
