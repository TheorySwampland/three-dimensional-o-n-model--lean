module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak

/-! The fourth cumulant bound needed from the positive-field cone, with two repeated real linear observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory

variable {N : ℕ+}

def projection {T : Type} [Fintype T] (i : Fin N) (f : T → ℝ) (σ : T → Spin N) :=
  ∑ x, f x * (σ x).val i

def centeredValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (ω : Ω) :=
  X ω - ∫ w, X w ∂μ

def fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) :=
  covariance (fun ω => centeredValue μ X ω ^ 2) (fun ω => centeredValue μ Y ω ^ 2) μ -
    2 * covariance X Y μ ^ 2

def Cone (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ+) (t : ℝ), 0 < t →
    ∀ (i j : Fin N) (f g : Box L r → ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |fourth (ensemble N L β ρ m r t) (projection i f) (projection j g)| ≤
        C * volume L r / field L ρ m t ^ 3

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
