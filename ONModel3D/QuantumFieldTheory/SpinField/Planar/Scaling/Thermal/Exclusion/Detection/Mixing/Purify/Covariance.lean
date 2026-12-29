module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-! Recover covariance by testing two nonnegative shifts at the
same cut. Centering uses the cut inner marginal, so the outer law
cancels exactly in the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

def constant (a : ℝ) : Observable := fun _ => a

theorem bounded_constant (a : ℝ) : IsBoundedObservable (constant a) :=
  ⟨measurable_const,|a|,fun _ => le_rfl⟩

theorem Dominated.positive (h : Dominated r m R d)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (cubeWall R : Set Site))
    (hF : ∀ ω, 0 ≤ F ω) (hH : ∀ ω, 0 ≤ H ω) :
    (∫ ω, F ω * H ω ∂(freeCube R).toMeasure) ≤
      d * (∫ ω, F ω ∂(freeCube m).toMeasure) * ∫ ω, H ω ∂(outside m R).toMeasure := by
  simpa only [abs_of_nonneg (hF _),abs_of_nonneg (hH _)] using h F H hf hs hh he

theorem Dominated.centered (h : Dominated r m R d)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    (hh : IsBoundedObservable H) (he : DependsOn H (cubeWall R : Set Site))
    (hm : ∀ ω, |F ω| ≤ M) (ho : (∫ ω, F ω ∂(freeCube m).toMeasure) = 0)
    (hu : ∀ ω, |H ω| ≤ 1) :
    (∫ ω, F ω * H ω ∂(freeCube R).toMeasure) ≤ (d-1)*M := by
  have hb := bounded_constant M
  have hi := bounded_constant 1
  have h₁ := h.positive (hb.add hf) (fun _ _ h => congrArg (M + ·) (hs h))
    (hi.add hh) (fun _ _ h => congrArg (1 + ·) (he h))
    (fun ω => neg_le_iff_add_nonneg'.mp (abs_le.mp (hm ω)).1)
    (fun ω => neg_le_iff_add_nonneg'.mp (abs_le.mp (hu ω)).1)
  have h₂ := h.positive (hb.sub hf) (fun _ _ h => congrArg (M - ·) (hs h))
    (hi.sub hh) (fun _ _ h => congrArg (1 - ·) (he h))
    (fun ω => sub_nonneg.mpr (abs_le.mp (hm ω)).2)
    (fun ω => sub_nonneg.mpr (abs_le.mp (hu ω)).2)
  have ha := add_le_add h₁ h₂
  rw [← integral_add ((hb.add hf).mul (hi.add hh) |>.integrable _)
    ((hb.sub hf).mul (hi.sub hh) |>.integrable _)] at ha
  have hj (ω) : (M + F ω)*(1 + H ω) + (M-F ω)*(1-H ω) = 2*M + 2*(F ω * H ω) := by ring
  simp only [Pi.add_apply,Pi.sub_apply,constant,hj] at ha
  rw [integral_add (integrable_const _) (((hf.mul hh).integrable _).const_mul _),
    integral_const_mul (2:ℝ) (fun ω => F ω*H ω),
    integral_add (integrable_const _) (hf.integrable _),
    integral_sub (integrable_const _) (hf.integrable _),ho,
    integral_add (integrable_const _) (hh.integrable _),
    integral_sub (integrable_const _) (hh.integrable _)] at ha
  simp only [integral_const,probReal_univ,one_smul] at ha
  linarith only [ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
