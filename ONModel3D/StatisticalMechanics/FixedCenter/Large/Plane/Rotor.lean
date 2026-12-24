module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! The conditional angles as two-component unit spins. The couplings are
those of the circle system and the field is along the first coordinate,
uniform-phase-diagram/arm/rotation.md, lines 32–40. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}

theorem re_point (s : Spin 2) : XY.re (XY.point s) = s.val 0 := by
  have h : XY.complexCoord s.val = (s.val 0 : ℂ) + (s.val 1 : ℂ) * Complex.I := rfl
  change (XY.complexCoord s.val).re = _
  simp [h]

theorem im_point (s : Spin 2) : XY.im (XY.point s) = s.val 1 := by
  have h : XY.complexCoord s.val = (s.val 0 : ℂ) + (s.val 1 : ℂ) * Complex.I := rfl
  change (XY.complexCoord s.val).im = _
  simp [h]

/-- The action of the two-component spins for fixed radii. -/
def rotorAction (u v : E → I) (A : E → ℝ) (g : I → ℝ) (η : I → Spin 2) : ℝ :=
  exchange u v A η + projection g 0 η

theorem continuous_rotorAction (u v : E → I) (A : E → ℝ) (g : I → ℝ) :
    Continuous (rotorAction u v A g) :=
  (continuous_exchange u v A).add (continuous_projection g 0)

theorem weight_points (u v : E → I) (A : E → ℝ) (g : I → ℝ) (η : I → Spin 2) :
    XY.angleWeight (charge u v) (Sum.elim A g) 1 (XY.points I η) =
      Real.exp (rotorAction u v A g η) := by
  rw [XY.angleWeight, rotorAction, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, mul_one, charge_edge, charge_site]
  refine congrArg Real.exp (congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [XY.inner_eq]
    rfl
  · exact congrArg (g i * ·) (re_point (η i))

omit [Fintype E] in
theorem integral_points (F : (I → Circle) → ℝ) :
    (∫ x, F x ∂XY.product I) = ∫ η, F (XY.points I η) ∂prior I 2 :=
  ((XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding F).symm

theorem angleAverage_eq_mean (u v : E → I) (A : E → ℝ) (g : I → ℝ) (F : (I → Circle) → ℝ) :
    XY.angleAverage (charge u v) (Sum.elim A g) 1 F =
      mean (rotorAction u v A g) (fun η => F (XY.points I η)) := by
  rw [XY.angleAverage, XY.partition, integral_points, integral_points]
  simp only [weight_points]
  rfl

variable (a b) in
/-- The edge couplings after conditioning. -/
def edgeCoupling (u v : E → I) (J : E → ℝ) (σ : I → Spin N) (e : E) : ℝ :=
  J e * (radius a b (σ (u e)) * radius a b (σ (v e)))

variable (a b) in
/-- The fields after conditioning. -/
def siteField (h : I → ℝ) (σ : I → Spin N) (i : I) : ℝ := h i * radius a b (σ i)

theorem bracket_eq_mean (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N)
    (F : (I → Circle) → ℝ) :
    bracket a b u v J h σ F =
      mean (rotorAction u v (edgeCoupling a b u v J σ) (siteField a b h σ))
        (fun η => F (XY.points I η)) := angleAverage_eq_mean _ _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
