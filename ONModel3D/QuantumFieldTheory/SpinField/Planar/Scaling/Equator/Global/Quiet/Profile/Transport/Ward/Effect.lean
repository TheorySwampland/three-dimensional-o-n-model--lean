module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Parts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The variation of the full field is the integral of the local
Ward action. The trace of the velocity changes the codimension
into the magnetic dimension exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

def effect (F : Frame) (a : Velocity) (ω : Point 2 → ℝ) (x : Point 2) :=
  action F a (3 - codim F.ν (F.t+ω x)) x

theorem divergence_action (hρ : 0 < F.ρ) (a : Velocity) (ω : Point 2 → ℝ)
    (σ : SpinConfiguration 2) (x : Point 2) :
    ∑ i, divergence F a i σ x -
      F.point x σ * codim F.ν (F.t+ω x) * a.weight x = effect F a ω x σ := by
  simp only [divergence_eq hρ,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,effect,action,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  push_cast
  ring

theorem field_variation (h : Regular B D M f ω)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (a : Velocity)
    (σ : SpinConfiguration 2) :
    Integrable (fun x => f x * effect F a ω x σ) ∧
    F.field (variation F a f ω) σ = ∫ x, f x * effect F a ω x σ := by
  let A (i : Fin 3) (x : Point 2) := current F a i σ x * fderiv ℝ f x (Pi.single i 1)
  let J (i : Fin 3) (x : Point 2) := divergence F a i σ x * f x
  let W (x : Point 2) := F.point x σ * codim F.ν (F.t+ω x) * a.weight x * f x
  have hA (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (A i) := (current_parts h hρ a i σ).1
  have hJ (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (J i) := (current_parts h hρ a i σ).2.1
  have he (i : Fin 3) : (∫ x, A i x) = -∫ x, J i x := (current_parts h hρ a i σ).2.2
  have hW : Integrable W :=
    ((((Frame.point_smooth hρ σ).continuous.mul
      ((Rigid.Special.Source.Insertion.continuous_codim hν).comp
        (continuous_const.add h.optical.continuous))).mul (weight_continuous a)).mul
      h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have ha := integrable_finsetSum _ hA
  have hj := integrable_finsetSum _ hJ
  have h₁ : (fun x => variation F a f ω x * F.point x σ) =
      fun x => -(∑ i, A i x) - W x := by
    funext x
    unfold A W
    rw [current_sum,variation]
    ring
  have h₂ : (fun x => f x * effect F a ω x σ) = fun x => (∑ i, J i x) - W x := by
    funext x
    unfold J W
    rw [← divergence_action hρ,← Finset.sum_mul]
    ring
  rw [h₂,Frame.field,h₁]
  refine ⟨hj.sub' hW,?_⟩
  have ha' : Integrable (fun x => -(∑ i, A i x)) := ha.neg
  rw [integral_sub ha' hW,integral_sub hj hW,integral_neg,
    integral_finsetSum _ hA,integral_finsetSum _ hJ]
  simp only [he,Finset.sum_neg_distrib,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
