module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry

/-! Changing from the net's dimensionless positions to the physical
frame of a root. Translations carry one inverse power of the spacing.
Angular derivatives carry none. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {I : Type} {ν : Grid.Law} {h : ℝ}

/-- The same reports at their physical positions, observed in the spin
configuration translated by the cell label a. -/
def place (T : Grid.Table I) (a : Site) (h : ℝ) (o e : Point 2) : Grid.Table I where
  root := T.root
  pos i := h • T.pos i + (o + e)
  signal u := T.signal u ∘ Posterior.shift a
  velocity i b j := Chain.cost h⁻¹ b • (T.velocity i b j ∘ Posterior.shift a)

theorem included_place (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (n : ℕ) (i : Fin n → I) :
    Grid.Included (place T a h o e) (h*M) n i ↔ Grid.Included T M n i := by
  simp only [Grid.Included, place, add_sub_add_right_eq_sub, ← smul_sub,
    Geometry.interaction_radius, Geometry.radius_smul hh.le, mul_le_mul_iff_right₀ hh]

variable [Fintype I]

theorem mixed_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (h : ℝ) (o e : Point 2) (Y : I × Fin 2 → ℝ)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    let U := place T a h o e
    Posterior.mixed ν U.signal U.velocity Y n i b =
      h⁻¹ ^ Chain.steps b * Posterior.mixed ν T.signal T.velocity Y n i b := by
  intro U
  have hp : MeasurePreserving (Posterior.shift a).symm ν.toMeasure ν.toMeasure :=
    Posterior.shift_preserving hν (-a)
  have hs (i j σ) : U.signal (i,j) ((Posterior.shift a).symm σ) = T.signal (i,j) σ := by
    simp only [U, place, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  have hv (i b j σ) : U.velocity i b j ((Posterior.shift a).symm σ) =
      Chain.cost h⁻¹ b * T.velocity i b j σ := by
    simp only [U, place, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      MeasurableEquiv.apply_symm_apply]
  rw [← Chain.cost_prod]
  exact Posterior.relabel_mixed (f := Equiv.refl I) (τ := (Posterior.shift a).symm)
    (S := T.signal) (R := U.signal) (V := T.velocity) (W := U.velocity)
    (y := Y) (z := Y) (a := Chain.cost h⁻¹) hp hs (fun _ _ => rfl) hv n i b

theorem rooted_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (Y : I × Fin 2 → ℝ) (ψ : RealTest) (n : ℕ) :
    Chain.rooted (place T a h o e) ν Y (h*M)
      (Flux.rigid (Flux.field (velocity ψ))) (Flux.boundary ψ) n =
      chain ν M (exactWeight ψ T h o e) T Y n := by
  classical
  unfold Chain.rooted chain
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included T M n i
  · rw [ite_eq_left ((included_place T a hh M o e n i).mpr hi), ite_eq_left hi]
    unfold Chain.atTuple
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mixed_place hν T a h o e Y n i b]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  · rw [ite_eq_right (mt (included_place T a hh M o e n i).mp hi), ite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
