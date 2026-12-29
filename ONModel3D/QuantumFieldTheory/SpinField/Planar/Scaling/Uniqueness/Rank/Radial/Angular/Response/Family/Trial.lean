module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Trial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Trial

/-! The physical trial identity holds before pairing against an
incoming observable, so the same mesh supports a moving inner window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Interaction
open Stress.Multiple.Expansion.Window (Valid kelvin)
open Thermal.Dose.Neutral.Fourier (product)
open Thermal.Infrared.Moving.Kelvin
open Wall.Read (clock gain sample)
open Wall.Read.Word (charge_eq item)
open Equator.Law (dimension)
open Response.Critical (spacing amplitude trial_image component_scale)

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {n : ℕ}

theorem sample_eq (hS : IsRawField S) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    (q : Fin n → Bool) {g : Fin n → RealTest} (hg : Valid g) (r : ℕ × ℕ) :
    observable (smear (spacing hu r) (amplitude ν S f Q hh hu r) q (kelvin (dimension f Q/2) ∘ g)) =
      sample ν hS f Q (dimension f Q) (clock r.1) (hu r.2) (item q (massWindow_valid (dimension f Q) hg)) := by
  let Δ := dimension f Q
  ext σ
  rw [evaluation hS _ _ q (exterior Δ (fun _ => 0) hg).compact,
    Wall.Read.Word.scaled_sample ν hS f Q hh Δ (clock r.1) (hu r.2) q (massWindow_valid Δ hg),
    charge_eq,charge_eq]
  refine Finset.sum_congr rfl fun l _ => congrArg ((product q l).re * ·) ?_
  apply Finset.prod_congr rfl
  intro k _
  simp only [smul_apply,smul_eq_mul,Function.comp_apply,trial_image hg]
  exact component_scale hS _ _ _ Δ σ (l k) (kelvin (Δ/2) (g k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
