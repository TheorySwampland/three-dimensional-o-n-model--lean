module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction

/-! Keep the coefficient and the residual in the same magnetic unit.
This allows two successive pieces of an insertion to be added without
changing the radius of the outer test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)

def Fit (ν : State) (α : ℝ) (X : Fin 2 → Observable) (l R : ℕ) (b W : ℝ) : Prop :=
  |b| * leg ν l ≤ W ∧
    ∀ i, prediction (X i - b • spin i) R ≤ W * price ν α l R

variable {ν : State} {α C W W' b b' : ℝ} {l r R : ℕ} {X Y : Fin 2 → Observable}

theorem Fit.mono (h : Fit ν α X l R b W) (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hR : 1 ≤ R) (hw : W ≤ W') : Fit ν α X l R b W' :=
  ⟨h.1.trans hw, fun i => (h.2 i).trans
    (mul_le_mul_of_nonneg_right hw (price_pos hν α hl hR).le)⟩

theorem Fit.combine (h : Fit ν α Y l R b W) (h' : Fit ν α (X - Y) l R b' W')
    (hν : IsFreeBoundaryState betaChi ν) (hx : ∀ i, IsBoundedObservable (X i))
    (hy : ∀ i, IsBoundedObservable (Y i)) : Fit ν α X l R (b+b') (W+W') := by
  constructor
  · refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (leg_pos hν l).le).trans ?_
    rw [add_mul]
    exact add_le_add h.1 h'.1
  intro i
  have hs : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have he : X i - (b+b') • spin i = (Y i - b • spin i) + ((X-Y) i - b' • spin i) := by
    rw [Pi.sub_apply, add_smul]
    abel
  rw [he, add_mul]
  exact (prediction_add_le ((hy i).sub (hs.smul b)) (((hx i).sub (hy i)).sub
    (hs.smul b')) R).trans (add_le_add (h.2 i) (h'.2 i))

theorem Fit.inward (h : Fit ν α X r R b W) (a : Growth ν α C)
    (hl : 1 ≤ l) (hr : l ≤ r) (hR : 1 ≤ R) :
    Fit ν α X l R b (C * ((r:ℝ)/l) * W) := by
  have hc := a.constant_pos
  have hw := (mul_nonneg (abs_nonneg _) (leg_pos a.free _).le).trans h.1
  constructor
  · refine (mul_le_mul_of_nonneg_left (leg_le a hl hr) (abs_nonneg b)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  intro i
  refine (h.2 i).trans ?_
  rw [← price_mul a.free α l (hl.trans hr),mul_assoc, mul_left_comm W]
  have hp := price_pos a.free α (hl.trans hr) hR
  exact (le_mul_of_one_le_left (mul_nonneg hw hp.le) (price_lower a hl hr)).trans_eq
    (by ring)

theorem fit_zero (a : Growth ν α C) (hl : 1 ≤ l) (hR : l ≤ R)
    (hw : 0 ≤ W) (hx : ∀ i, prediction (X i) R ≤ W) :
    Fit ν α X l R 0 (C * ((R:ℝ)/l) * W) := by
  have hc := a.constant_pos
  constructor
  · rw [abs_zero,zero_mul]
    positivity
  intro i
  rw [zero_smul,sub_zero]
  exact (hx i).trans ((le_mul_of_one_le_left hw (price_lower a hl hR)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
