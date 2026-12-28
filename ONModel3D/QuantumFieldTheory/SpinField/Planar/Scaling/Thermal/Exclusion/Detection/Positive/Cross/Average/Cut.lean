module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projected
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Axial

/-! An arbitrary observable below the reflection plane may be
paired against the translated transpose. A quarter-turn average
can be passed from one leg to the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Axial (origin)
open Positive.Opposite (reverse turn)
open Mixing (reflection average averaged)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

theorem reflected {p t : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) {X : Observable}
    (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) (J : Kernel ↥(square t)) :
    (∫ σ, X σ * read t (transpose J) (shift (origin p) σ) ∂vacuum) =
      reflection X (read t J) p := by
  let H : Observable := ⟨fun σ => X (shift (-(origin p)) σ),
    X.continuous.comp (continuous_shift _)⟩
  have hd : DependsOn H (square t : Set Site)ᶜ := by
    intro σ τ e
    refine hx fun x h => e (-(origin p)+x) ?_
    intro hz
    have hv : (-(origin p)+x) 2 = 0 := (Finset.mem_filter.mp hz).2
    simp only [origin,Pi.add_apply,Pi.neg_apply,Pi.single_eq_same] at hv
    change x 2 ≤ (p:ℤ) at h
    omega
  have hs (σ : SpinConfiguration 2) : H (shift (origin p) σ) = X σ := by
    refine congrArg X (funext fun x => congrArg σ ?_)
    exact add_neg_cancel_left (origin p) x
  have h (Y : Observable) :
      (∫ σ, Y (shift (origin p) σ) * X σ ∂vacuum) =
        ∫ σ, Wall.predict (square t) Y σ * H σ ∂vacuum := by
    rw [← Wall.pull Y H.continuous.measurable hd (Wall.integrable H),
      ← Axial.displaced p (fun σ => Y σ * H σ)]
    simp only [hs]
  have hr := h (read t (transpose J))
  rw [Opposite.predict_transpose ht (transpose J),
    show transpose (transpose J) = J from rfl,← h (reverse (read t J))] at hr
  refine Eq.trans ?_ (hr.trans ?_)
  · exact integral_congr_ae (.of_forall fun _ => mul_comm ..)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change read t J (turn (shift (origin p) σ)) * X σ = _
    rw [Axial.shift_turn,mul_comm]

theorem one_side (X Y : Observable) :
    (∫ σ, average X σ * average Y σ ∂vacuum) = ∫ σ, average X σ * Y σ ∂vacuum := by
  rw [Mixing.average_dual (.of_continuous (average X).continuous),← Mixing.orbit_eq]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [Mixing.orbit_apply (Mixing.orbit X),Mixing.orbit_invariant]; ring)

theorem dual (p : ℕ) (X Y : Observable) :
    reflection (average X) Y p = reflection X (average Y) p := by
  let f := axisReflection 2 (2*p)
  let Z : Observable := ⟨fun σ => Y (σ ∘ f),
    Y.continuous.comp (continuous_pi fun _ => continuous_apply _)⟩
  have he (σ : SpinConfiguration 2) : Mixing.orbit Z σ = average Y (σ ∘ f) := by
    rw [← Mixing.orbit_eq,Mixing.orbit_apply,Mixing.orbit_apply]
    rfl
  have h := Mixing.average_dual (Y := X) (X := Z) (.of_continuous Z.continuous)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (.of_forall fun _ => mul_comm ..)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [he,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
