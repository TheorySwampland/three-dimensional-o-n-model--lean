module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Face

/-! # The two end densities between aligned and crossed pins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

theorem plane_one (V : Type) :
    (XY.re ∘ (1 : V → Circle)) = 1 ∧ (fun k => |XY.im ((1 : V → Circle) k)|) = 0 := by
  constructor <;> funext k <;> simp [XY.re,XY.im]

theorem plane_negative (V : Type) :
    (fun k => |XY.im ((-1 : V → Circle) k)|) = 0 ∧
      (fun k => -XY.re ((-1 : V → Circle) k)) = 1 := by
  constructor <;> funext k <;> simp [XY.re,XY.im]

theorem face_parallel (hd : Disjoint S T) (hs : Separate S T x y J) (hJ : 0 ≤ J)
    (hS : S.Nonempty) (hT : T.Nonempty) (hf : ∀ k ∈ S, f k ∈ S)
    (hg : ∀ k ∈ T, g k ∈ T) (a b : V → Circle) :
    let M := face S T (graphWeight x y J) f g
    M a 1 1 * M 1 b 1 ≤ M 1 1 1 * M a b 1 := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨j,hj⟩ := hT
  dsimp only
  simp only [← normal_mass x y J hd hi hj hf hg,marked_zero,Chart.normal,
    (plane_one V).1,(plane_one V).2]
  exact hs.parallel_bound hJ _ _ (abs_re a) (fun _ => abs_nonneg _)
    (abs_re b) (fun _ => abs_nonneg _)

theorem face_crossed (hd : Disjoint S T) (hs : Separate S T x y J) (hJ : 0 ≤ J)
    (hS : S.Nonempty) (hT : T.Nonempty) (hf : ∀ k ∈ S, f k ∈ S)
    (hg : ∀ k ∈ T, g k ∈ T) (a b : V → Circle) :
    let M := face S T (graphWeight x y J) f g
    M 1 (-1) quarter⁻¹ * M a b quarter⁻¹ ≤ M 1 b quarter⁻¹ * M a (-1) quarter⁻¹ := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨j,hj⟩ := hT
  dsimp only
  simp only [← crossed_mass x y J hd hi hj hf hg,marked_zero,Chart.normal,Chart.crossed,
    (plane_one V).1,(plane_one V).2,(plane_negative V).1,(plane_negative V).2]
  exact hs.orthogonal_bound hJ _ _ (abs_re a) (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _) (fun k => by rw [abs_neg]; exact abs_re b k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
