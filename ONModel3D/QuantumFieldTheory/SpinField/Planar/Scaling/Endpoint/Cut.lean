module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Definition

/-! A weighted finite-volume form of the two independent face estimates
in sector/fold.md. Testing against arbitrary nonnegative costs allows the
two copies to be integrated out one at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open Filter MeasureTheory NonGaussian Bridge Bridge.Prediction
open StatisticalMechanics.Directional (adjacent)

/-- Squared radii in the interior cube. The two external radii are included. -/
def inside (R : ℕ) (t : Site → ℝ) (x : Site) : ℝ :=
  if h : 0 ∈ box R ∧ x ∈ box R then
    response (freeGraph Threshold.betaChi_pos.le (box R)) (fun z => t z.val)
      ⟨0, h.1⟩ ⟨x, h.2⟩
  else 0

theorem inside_nonneg (R : ℕ) (t : Site → ℝ) (x : Site) : 0 ≤ inside R t x := by
  unfold inside
  split
  · exact response_nonneg _ _ _ _
  · exact le_rfl

theorem inside_mono (R : ℕ) {t u : Site → ℝ} (h : t ≤ u) (x : Site) :
    inside R t x ≤ inside R u x := by
  unfold inside
  split
  · exact response_mono (freeGraph Threshold.betaChi_pos.le (box R))
      (q := fun z => t z.val) (r := fun z => u z.val) (fun z => h z.val) _ _
  · exact le_rfl

/-- The Simon inequality at divergence, for cutoffs of finite support. -/
def CutBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (t : Site → ℝ), 0 ≤ t → t ≤ 1 →
    (∀ y, y ∉ box R → t y = 0) →
    1 ≤ 1 - t 0 + C * ∑ x ∈ box R, ∑ y ∈ adjacent x, inside R t x * (1 - t y)

/-- Simultaneous linear tests of the losses at vertices and the surviving
two-point functions. All points being tested lie on the near side or the face. -/
def FaceBound (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (R : ℕ) (e : Side) (c : ℝ) (A B : Site → Site → ℝ), 0 ≤ c →
    (∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ A x y) →
    (∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y) →
    ∀ d : ℝ, (∀ t : Site → ℝ, 0 ≤ t → t ≤ 1 → (∀ y ∈ face 0 R e, t y = 0) →
      d ≤ c * (1 - t 0) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (A x y * (1 - t y) + B x y * inside R t x)) →
    d ≤ c * twoPoint ν (mirror R e 0) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
      (A x y * twoPoint ν (mirror R e y - y) +
        B x y * (twoPoint ν x - twoPoint ν (mirror R e x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
