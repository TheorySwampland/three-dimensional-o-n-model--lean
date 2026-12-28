module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Relabel

/-! # Cubic covariance of the finite report table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix

namespace Cube

variable {I : Type} {π : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool} {T U : Table I} {ν : Law}

structure Rotated (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (T U : Table I) : Prop where
  root : U.root = T.root
  pos : ∀ i, U.pos i = turn (frame π s) (T.pos i)
  signal : ∀ i j σ, T.signal (i,j) (spin π s σ) = U.signal (i,j) σ
  velocity : ∀ i b j σ, T.velocity i b j (spin π s σ) =
    Chain.sign π s b * U.velocity i (Chain.relabel π b) j σ

theorem rotated_table (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ)
    (ω : Net.Public H) (he : Root.offset (act π s H ω).1 = turn (frame π s) (Root.offset ω.1)) :
    Rotated π s (Net.table W ν H k ℓ M ω) (Net.table W ν H k ℓ M (act π s H ω)) where
  root := rfl
  pos _ := rfl
  signal i j σ := by
    simp only [Net.table, center_act π s H ω he]
    simpa only [Option.elim_none, Option.map_none, one_mul] using!
      channel π s W ν (Net.reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i)
        (Net.center k ℓ ω.1 ω.2.1 i) none j σ
  velocity i b j σ := by
    simp only [Net.table, center_act π s H ω he]
    exact channel π s W ν (Net.reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i)
      (Net.center k ℓ ω.1 ω.2.1 i) (some b) j σ

theorem Rotated.included (h : Rotated π s T U) (M : ℝ) (n : ℕ) (i : Fin n → I) :
    Included U M n i ↔ Included T M n i := by
  simp only [Included, h.root, h.pos, ← turn_sub, Geometry.interaction_radius, turn_radius]

variable [Fintype I]

omit [Fintype I] in
theorem Rotated.report_eq (h : Rotated π s T U)
    (σ : SpinConfiguration 2) (ξ : I × Fin 2 → ℝ) :
    Grid.report T (spin π s σ) ξ = Grid.report U σ ξ := by
  funext u
  exact congrArg (· + ξ u) (h.signal u.1 u.2 σ)

private theorem relabel_velocity (ν : Law) (U : Table I)
    (y : I × Fin 2 → ℝ) (e : Posterior.Axis → Posterior.Axis) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis),
      Posterior.mixed ν U.signal (fun j a => U.velocity j (e a)) y n i b =
        Posterior.mixed ν U.signal U.velocity y n i (e ∘ b) := by
  rintro (_ | (_ | (_ | (_ | n)))) i b <;> rfl

theorem Rotated.mixed (h : Rotated π s T U) (hν : IsFreeBoundaryState betaChi ν)
    (y : I × Fin 2 → ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Posterior.mixed ν T.signal T.velocity y n i b =
      (∏ j, Chain.sign π s (b j)) *
        Posterior.mixed ν U.signal U.velocity y n i (Chain.relabel π ∘ b) := by
  have he := Posterior.relabel_mixed (f := Equiv.refl I) (R := T.signal) (S := U.signal)
    (W := T.velocity) (V := fun j a => U.velocity j (Chain.relabel π a)) (y := y) (z := y)
    (spin_preserving π s hν) h.signal (fun _ _ => rfl) h.velocity n i b
  rw [relabel_velocity ν U y (Chain.relabel π) n i b] at he
  exact he

end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
