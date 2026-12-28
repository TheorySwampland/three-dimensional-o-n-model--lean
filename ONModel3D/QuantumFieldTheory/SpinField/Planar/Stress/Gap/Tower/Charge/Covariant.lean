module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Covariant.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Acts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map

/-!
# Conjugating the local action by a signed permutation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}


variable {ι : Type} {H : PointSource.Collection ι} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {ρ : P.carrier → ι} {Δ b C : ℝ} {L : ℕ → ℕ+}

open Shell.Visitor (Schedule)

open Visitor.Global (scaled)
open Tier (Space)
open Tier.Ward (Velocity Covariant)
open Grading (Action)

variable {A : Action P.carrier} {R : Readings P}

/-- The separated pairing detects the action on the physical
quotient. The auxiliary cutoff is radial about the active point. -/
theorem Acts.covariant (h : Acts H τ ρ A R.G) (S : Symmetry P)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (hs : Schedule Δ b z (mesh ∘ n) L C)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress R.growing hs (Insertion.pair t)).X) :
    Covariant A S := by
  intro g v w s hv x
  let U := s • w.act A (S.rotate g x)
  suffices h₀ : v.act A x = S.rotate g.inverse U from
    (congrArg (S.rotate g) h₀).trans (S.rotate_inverse' g U)
  apply sub_eq_zero.mp
  apply R.separated S
  intro t ht y
  rw [map_sub,LinearMap.sub_apply]
  apply sub_eq_zero.mpr
  let q := point.symm (g.loc (point t))
  have hq : point q = g.loc (point t) := point.apply_symm_apply _
  have h₁ : point t ≠ 0 := (map_ne_zero_iff point point.injective).mpr ht
  have h₂ : point q ≠ 0 := by rw [hq]; exact (map_ne_zero_iff _ g.loc.injective).mpr h₁
  have hq' := (map_ne_zero_iff point point.injective).mp h₂
  have hi : Function.Injective (![0,point t] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr h₁.symm
  have hj : Function.Injective (![0,point q] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr h₂.symm
  obtain ⟨r,hf,hf'⟩ := ((isolated_small hi 0).and (isolated_small hj 0)).exists
  have hu := Cubic.transport R S hH hρ hs hτ g x y h₁
    (V := v.field) (U := s • w.field) hv r
  rw [← hq, velocity_smul, h q hq' _ _ w (scaled 0 r) hf', h t ht _ _ v (scaled 0 r) hf] at hu
  have hm := R.core_motion S g (point t) (S.rotate g.inverse U) y
  rw [S.rotate_inverse',← hq] at hm
  exact hu.symm.trans ((show s • R.G q (w.act A (S.rotate g x)) (S.rotate g y) =
    R.G q U (S.rotate g y) by rw [show U = s • w.act A (S.rotate g x) from rfl,
      map_smul,LinearMap.smul_apply]).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
